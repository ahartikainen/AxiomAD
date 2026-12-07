# Round 16: proof-first continuation

Baseline: round 15, `743850c1df87a09c4d64859c3da87fa319700531`.
No native runtime, compiler optimization, wire format, Stan importer, public
API, execution policy or benchmark workload is changed. In particular,
`Ordered` remains the default. The purpose is to close concrete mathematical
obligations and expose what is still required before enabling rewrites.

## Checked obligations

| Module | Statements | Verified contract | Still not established |
|---|---:|---|---|
| `FusedNormalAD` | 9 | Typed scalar/vector broadcast, lane score and score tangent, lane-ordered scatter-add, JVP/seeded VJP pairing and tangent of the seeded pullback. Rational fixture. | Rust refinement, normal frontend masks, HVP runtime, invalid floating values |
| `FusedNormalSchedule` | 10 | Checked width decode for a known lane count, address mapping, exact fold/reduction, fused target, shared reciprocal/log-scale/gradient hoists, fixed-scale normalizer offset and derivative invariance | Whole-instruction parser, automatic pattern/dependency recognition, guards and lifetime, floating evaluation |
| `NormalCompressionCertificate` | 9 | Actual factorized residual and regression score identities, conditional parameter-box error bounds for value and beta/log-sigma gradients, classical JVP along coefficient and log-scale curves | Construction of a sound rounded certificate, evaluation roundoff, HVP error bound, exact Stan model/mask recognition |
| `SeenAdjoint` | 11 | First copy vs subsequent add, reset and read semantics, repeated reverse writes, zero seed skip, induction over a supplied reverse edge schedule; arbitrary stale workspaces | Proof that each Rust instruction and coefficient tape produces those edges and correct topology; bounds, aliasing, error/status and FFI; IEEE behavior |
| `ReductionTreeError` | 5 | Exact multiset-preserving reduction, conditional accumulated error, cross-schedule discrepancy, total shard ownership | Native ownership/coverage and actual operation tree; valid local rounding models, concurrency/race freedom and device libraries |

`mixed_pullback_correct` includes the derivative of a variable reverse seed
`w`; setting `w=1`, `dw=0` gives the HVP in argument coordinates along a
straight-line direction. For a composed nonlinear parameter transform,
its own derivative and second derivative still belong to the outer graph
proof. `decode_width_iff` validates the individual width for a supplied
nonempty lane count; it is not a proof of the whole Rust input parser.
The normal mask proof handles a fixed scale; it is not a complete proof
of all Stan normal overloads or all-data proportional evaluation.

## Compression certificate

Let the original data be `(X,y)` and the compressed representation be
`(R,z,rho)`. For either representation form exact fixed-data statistics
`c = tail^2 + sum(y_i^2)`, `b = X^T y`, `G = X^T X`, with `tail=0` for
the original and `tail=rho` for the compressed representation. These are
certificate statistics only. Do not evaluate the production residual as
`c - 2 beta^T b + beta^T G beta`.

For `|beta_j| <= B_j` the proven `rssBudget` is

    E = |c-c_hat| + 2 sum_j B_j |b_j-b_hat_j|
        + sum_jk B_j B_k |G_jk-G_hat_jk|.

The coefficient-score budget is

    E_j = |b_j-b_hat_j| + sum_k B_k |G_jk-G_hat_jk|.

With positive sigma and identical original observation count and normalizer,
these imply compression-only errors `E/(2 sigma^2)` in value,
`E_j/sigma^2` in beta-gradient coordinate j, and `E/sigma^2` in log-sigma
gradient. There is no full-rank hypothesis. The comparison is between
exact-real interpretations of the supplied original and compressed
coefficients; an inaccurate factorization yields nonzero defects and is
not assumed to be orthogonal. Check a region's parameter and scale bounds
at evaluation time, or compute a pointwise bound, before relying on it.
A small sigma can invalidate an otherwise small compression error.

A future implementation must compute the coefficient defects exactly from
represented inputs or enclose them with outward rounding. It must include
forward residual, score, exp/log, conversion, and reduction evaluation
errors in the total budget. Merely comparing two rounded Gram matrices is
not a certificate. A rejected or unsupported case should use the original
semantics. Any approximate likelihood used by a sampler needs an explicit
numerical policy; local error tolerances alone do not prove that the sampled
stationary distribution is identical. No such approximation is enabled.

## Reverse executor correspondence

The new model specifically targets `structured/first_order.rs`'s `accum`,
`add_coeff`, `seen.fill(false)`, first-write copy and reverse unseen-skip.
The proof-level slot uses a flag and payload; observing an unseen slot
returns exact zero. `run_correct` proves a lazy sweep agrees with the dense
zero-initialized sweep for a given scalarized list of local Jacobian edges.
`reuse_correct` quantifies over arbitrary old slot payloads. The model's
clear operation marks a processed slot as dead. It does not assert that a
particular Rust vector length, index, coefficient alias, borrow or pointer
is valid. Its zero-annihilation proof is an exact semiring fact, not a claim
that `0 * NaN`, overflow, signed zero, or guard behavior is equivalent in
IEEE arithmetic. Native failure/partial-write semantics need a separate
model, and primal guards must not be skipped on inactive paths.

## Reduction and parallelism contract

A complete leaf multiset (not only a leaf count) is required to prove two
schedules have the same exact sum. A total owner map partitions all finite
lanes into shards, including empty shards, and addition recombines their
partial sums. The theorem applies to each coordinate of a gradient or HVP.
The `budget` adds leaf errors and a sound bound on each rounded addition
at the actual rounded child values. With such contracts for both trees,
their difference is at most the sum of their budgets. The local rounding
hypothesis is abstract and must be restricted/justified for actual finite
IEEE operands, including subnormal, overflow and exceptional behavior.
This is not a thread or GPU execution implementation.

## Remaining proof gates, in order

1. **Compiler semantics and recognition.** Connect the exact normal
   executable to the actual shape-typed DAG and portable representation.
   Prove the matcher constructs a witness of the original residual/log
   reduction (including broadcast, indices, aliases, data/parameter effects,
   original guards, output seed, all target modes and Jacobian terms).
   Prove contextual substitution preserves exact value and VJP/HVP, and
   rejected matches leave the original graph unchanged. The proof of a
   scalar identity is insufficient to enable fusion.
2. **Concrete gradient-executor correspondence.** Connect every native
   primitive's forward and pullback to the scalarized edge schedule,
   including linear/batch/compact storage, coefficients, repeated reads,
   solve, gather/scatter, cached slopes, activity, and source guards. Prove
   topological bounds, workspaces/initialization and validated error paths.
   Then link implementation to this reference via machine refinement or
   justified translation validation. Do not claim Rust memory safety from
   an abstract real-valued state machine.
3. **Portable grammar and parser.** Complete accepted/rejected raw V3 text
   grammar, whitespace/lexical rules, resource and integer limits, typed
   shapes and all indices, coefficient expression stack, actual rational
   to f64 conversion, serialization roundtrip and untrusted input safety.
4. **IEEE layer.** Specify finite binary64 decode, rounding and exception
   policy. Prove local arithmetic bounds, including division, FMA versus
   unfused arithmetic, subnormals, and ordered/parallel reductions. Obtain
   implementation-specific log/exp/log1p/etc. error contracts. Instantiate
   the mathematical budgets with an independent outward-rounded checker.
5. **Certified compression and general fused distributions.** Prove fixed
   data identity/lifetime, actual parameter-domain admission and total
   error bound, including HVP if offered. Extend normal's executable
   value/gradient/HVP/guard/mask pattern to other distributions. Prove and
   reject unsupported cases rather than extrapolating from normal.
6. **Execution development only after the relevant gate.** Add matching
   serial fused lowering and certified compression first, then compare
   against optimized Stan. SIMD, parallel CPU and GPU must pass the same
   semantic and numerical admission criteria; no new performance change
   is included here. Use the existing measured-cost model only for eligible
   plans. Validate sampling separately with a common sampler and ESS/s.

## Validation and reproducibility

Toolchain: Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
Rust/Cargo 1.100.1. All five newly registered cases (44 listed theorems)
pass the existing isolated dependency build and strict kernel axiom audit
using only `propext`, `Classical.choice`, and `Quot.sound` as needed.
The exact-rational normal and repeated/stale adjoint fixtures also run.
The 150 earlier case registrations and source bytes are unchanged; the
combined registry has 155 cases and 616 listed theorem statements. The
full combined Mathlib research run is still required; this is a targeted
new-case run. The core Lean library builds and tests pass, its declaration
axiom audit passes, and unchanged Rust/Python regression tests pass. No
new performance measurements or comparisons against Stan are claimed.

From the repository root, with the pinned tools available:

```sh
lake --no-cache --wfail build AxiomAD
python scripts/test_mathlib_research.py
python scripts/run_mathlib_research.py --mathlib /path/to/mathlib4 \
  --output round16-audit --case-filter round16-
lake exe axiomad-tests
python scripts/audit.py
lake env lean -DwarningAsError=true Audit.lean
```
