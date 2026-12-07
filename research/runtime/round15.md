# Round 15: fusion, proof coverage and execution planning

Baseline: `5cce056e30ec47980a160272ab4a5d2621f91490` (round 14).
This is an experimental increment, not a replacement for the existing executor.

## Recovered offline environment

The existing offline archives contain Lean 4.36.0 (commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib 4.36.0 (commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) and Rust 1.100.1. All archive
checksums matched. The targeted imports and four new proofs were checked
with `-DwarningAsError=true` and `#print axioms`: only `propext`,
`Classical.choice` and `Quot.sound` occur. The full Mathlib import smoke
check timed out; the complete research corpus was not rerun here.

## Native kernel and exact model

For each lane with residual `r = y - mu`, positive `s = sigma`, `z = r/s`,
and explicit term masks `k` and `c`, the target is
`-z*z/2 - k*log(s) - c`. The argument scores are
`-z/s`, `z/s`, `(z*z-k)/s`. A shared scalar's cotangent is the sum of its
lane contributions. When the scale is shared, its score is
`(sum(z*z) - n*k)/s`. The Rust prototype takes caller-owned, nonaliasing
output buffers, does not allocate on successful evaluation, and checks
finite inputs, positive scale and shape constraints. It supports nonempty
reductions only. It has no HVP, parser instruction, proof of native
refinement or guarantee about IEEE errors. It may return an error on
extreme values or a different rounded result from the primitive schedule.
Mask and activity decisions are external obligations, not automatic claims.

The Python exact oracle computes quadratic values and first/second
scores without approximating a logarithm. The NumPy augmented QR
experiment targets fixed dense X and y with a common scalar sigma. For
`N > P`, factor `[X y] = Q [R z; 0 rho]`. Then the residual square is
`||z - R beta||^2 + rho^2`, and a positive scale can be applied afterward.
The prototype preserves rho directly, supports rank-deficient examples,
and intentionally avoids a Gram subtraction. It has no verified floating
factorization, certificate, Stan integration or automatic recognition.

## Local performance diagnostic

Rust release, one process, fixed observations, scalar mu and sigma,
proportional target, warm median of seven timing samples. Native
primitive and fused output/gradient are checked for agreement first.
Microseconds per evaluation (one host; not a new Stan comparison):

| N | Prepared V3 | Explicit fused | Speedup |
|---:|---:|---:|---:|
| 12 | 0.850 | 0.210 | 4.05 |
| 100 | 4.526 | 1.305 | 3.47 |
| 1,000 | 41.542 | 12.832 | 3.24 |
| 5,000 | 209.551 | 63.554 | 3.30 |
| 20,000 | 850.824 | 290.738 | 2.93 |

The NumPy QR diagnostic (one BLAS thread) at N=100,000, P=4: setup
5,430 us, direct evaluation 385 us, compressed evaluation 16.0 us,
24.1x warm speedup, estimated first profitable evaluation 15. At P=32:
setup 63,863 us, direct 2,642 us, compressed 17.9 us, 148x warm speedup,
first profitable evaluation 25. These compare NumPy implementations,
not Rust with Stan. They do not establish numerical equivalence or ESS/s.

## Proof and optimization gate

1. Register exact semantics (value, derivative and domain), target masks,
   shape/broadcast mapping, derivative orders, active/fixed dependency
   information and alias restrictions for each fusion. Prove the concrete
   finite reduction, scatter/pullback and HVP correspondence, not merely
   an abstract scalar formula.
2. Provide typed matcher and lowering certificates: exact source-to-IR
   correspondence, no illegal data caching, correct guards, all target
   modes, and consistent treatment of transforms/Jacobians. Preserve the
   ordered fallback. Validate serialization, parser bounds and resource
   accounting. No implicit reassociation under Ordered.
3. Prove execution refinement for native forward/adjoint accumulation,
   liveness, checkpoint replay, aliasing and initialization, including
   coefficient and shared-parameter pullbacks. Audit every new primitive
   for first and second order; compare with the exact reference and
   independent differentiated programs. Include invalid and extreme inputs.
4. IEEE contract: explicit binary64 arithmetic/reduction tree, FMA policy,
   rounding, subnormals/overflow/underflow and special-function domain/error
   bounds. QR requires a numerical factorization/residual certificate and
   error propagation to value and gradient, with a fallback. Sampling at
   selected points is diagnostic, not an all-input proof.
5. Optimize serial first: hoist fixed validation and data computations,
   specialize scalar/vector broadcast and activity, avoid intermediate
   vector writes, inspect release assembly, test independent-lane SIMD,
   cache locality, contiguous storage, reduction strategies, and optional
   BLAS. Existing AVX2 forward/reverse lane actions are not evidence of
   vectorized fused normal execution. Compare allocations, cycles and
   bytes, not just wall time.
6. Compare against identical Stan targets and unconstrained coordinates:
   normalized/proportional semantics, Jacobian flags, equal model/data,
   stanc O0/O1/Oexperimental, vectorized likelihood and specialized GLM
   baselines. Measure construction, compile and warm gradient separately,
   along with error distribution, memory and model coverage; widen to
   PosteriorDB. Test sampling with a controlled common sampler where
   possible and report ESS/s, divergences, R-hat, energy and gradient calls.

## Parallel and device execution

First use independent chains (shared immutable data, isolated workspaces,
independent RNG streams). For one chain, split only proven additive factors
or independent DAG regions. An observation shard produces a partial target
and a partial parameter gradient; shared scores must be summed before
pullback through shared intermediates. Repeated/scatter indices must add,
not overwrite. Prove nonoverlap/coverage and the adjoint/HVP composition.
The new shard theorem is only the exact additive reduction. It says nothing
about finite-precision order, concurrent execution or GPU kernels.

Native persistent worker threads are generally the first within-chain
backend to test: no per-gradient process spawn or serialized tape. Processes
can still be useful for chain isolation or external memory placement. GPU
execution needs resident fixed data, batched work, f64 capability checks,
transfer/launch costs, deterministic reductions or explicit numerical policy,
and a device-specific value/gradient error contract. A leapfrog trajectory
is sequential across steps; use parallel factor work within a step or
independent chains. Avoid nested chain/thread/BLAS oversubscription.

The cost selector in `execution_cost.py` ranks only semantically and
numerically eligible plans. For G equivalent gradient calls, use
`T = setup + G*gradient + other`, and compare plans on measured times.
A parallel gradient includes communication, reductions, scheduling,
transfers, launch and nonparallel work. A faster gradient does not imply
an identical HMC/NUTS trajectory: adaptation and numerical differences can
change the number of gradients and ESS. Final backend selection should use
observed sampling diagnostics and ESS/s. No parallel execution backend or
GPU performance measurement is introduced by this patch.

## Reproduce

From `research/runtime/rust`, run `cargo test --offline --all-targets`,
`cargo build --release --offline`, and
`cargo run --release --offline --example fused_normal_bench`. From
`research/runtime`, run `python -m unittest discover -v` and
`OPENBLAS_NUM_THREADS=1 python bench_qr_experiment.py` (NumPy required for QR).
Run the strict Mathlib research audit for `round15-fused-normal` with the
existing audit harness, and full combined CI before merging.
