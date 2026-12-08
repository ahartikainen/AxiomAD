# Round 49: shaped HVPs and fused GLMs

## Scope

`v4_bulk::Plan` retains the Round 48 layout and schedule. Its gradient
workspace uses `f64`; `mixed_workspace().hvp(inputs, direction)` uses
forward-over-reverse directional dual arithmetic in the same planned spans
and returns `(value, gradient, H*v)`. Directions follow active input order,
with inactive input tangents zero. The dual fields are stored together;
there is no dense Hessian or per-evaluation heap allocation. Both fields
are initialized on adjoint reuse. The runtime remains binary64-only and
separate from V3 and discrete scalar V4.

`Op::Glm` explicitly selects one fixed-design likelihood: normal with an
unconstrained log-scale register, Bernoulli-logit, or Poisson-log. The normal
lane uses `z=(eta-y)*exp(-s)`, `-0.5*z*z-s`, local scores `-z*exp(-s)` and
`z*z-1`; no scale transformation Jacobian is silently added. Bernoulli
uses sign-dependent `exp`/`ln_1p` expressions for stable value and scores.
Poisson uses `y*eta-exp(eta)`. Fixed additive normalizers are omitted.
Observations are immutable f64 storage but counts are checked exact
nonnegative i32 integers (0/1 for Bernoulli). Shapes, matrix lengths,
finite data and scale operand types are validated at preparation. Finite
primal/tangent and pullback checks reject unsupported numerical extremes.
A zero or nonfinite inverse scale is rejected; this is conservative
admission, not an assertion of identical rejection semantics to Stan.
Neither automatic fusion nor a native general importer is introduced.
The mixed evaluator differentiates the mathematical operations; its output
is not the derivative of the piecewise-constant rounded machine program.

## Proof and testing scope

`BulkGlmContracts` adds 17 named exact-real theorems: stable Bernoulli
value/score/curvature branches, first and second score derivatives,
Poisson derivatives, joint normal log-scale derivatives, seeded score
products, fixed-matrix transpose accumulation and shared-scale reduction.
Fresh dependency audit passed 3/3 cases (36 listed theorems, 17 new and 19
historical), 64 local declarations, 46 local theorem declarations, no
unexpected axioms or unsafe declarations in the audited modules. These
are local mathematical contracts, not native Rust/LLVM correspondence or
certified errors for libm exp/ln_1p, nor a whole shaped mixed schedule proof.
Combined research registry: 2207 ordinary + 41 optional = 2248 named
research theorems; no full historical rebuild in this round.

49 Rust tests pass in debug and release, including 512 randomized shaped
DAG points checked against independent full forward Hessians (and
packed/unpacked bitwise comparisons), 576 GLM points checked against
independent analytic formulas (three families, six widths, two row counts,
16 points), stable logistic tails, count/shape rejection, inactive and
disconnected inputs, non-unit downstream seeds and recovery. Clippy
passes with warnings as errors. Python runtime tests: 35; research harness
tests: 11. The tests and benchmark observe no Rust heap allocation calls
in warmed gradient and HVP batches. They do not measure C++ allocations.

## Matched benchmarks

Four coefficients, plus log-scale for active normal. 64 parameter vectors
and directions per workload/size, nine rotated batches, single-thread,
no prior. Stan model for three GLMs uses specialized Stan GLM functions;
fixed normal uses the Round 48 dot-self target. `propto=true`, unconstrained
parameters, Jacobian flag true (no constrained parameters in these models).
Rust release opt-level 3. Stan 2.40.0, BridgeStan 2.9.0, clang++, stanc --O1.
C++ model and bridge translation units built separately at -O2 and -O3;
external dependency libraries reused. A separate -O3 build enables
BRIDGESTAN_AD_HESSIAN=true (actual nested AD). No fast-math flag added.
Benchmark verifies model-reported Stan/BridgeStan version, stanc flag,
Hessian mode and unconstrained parameter names; compiler command logs
and shared-library hashes establish C++ optimization levels.

At n=5000, first-run median microseconds:

| Target | V4 gradient | Stan -O2 gradient | Stan -O3 gradient | V4 value/grad/HVP | Stan -O3 nested AD value/grad/HVP |
|---|---:|---:|---:|---:|---:|
| Fixed normal | 8.8136 | 13.9698 | 13.1352 | 21.1724 | 550.2634 |
| Normal log scale | 14.1887 | 13.1589 | 11.3867 | 58.4494 | 886.0494 |
| Bernoulli logit | 121.4844 | 73.6418 | 73.3113 | 158.3567 | 1042.7211 |
| Poisson log | 35.8843 | 53.5388 | 51.3306 | 67.5708 | 897.0859 |

BridgeStan HVP API returns value/H*v only: for equal output contracts the
nested-AD mixed benchmark also calls its gradient API. Stan AD-mode
first-order timing is separately recorded in CSV. This is not a claim
about a standalone HVP call, other Stan implementations, or overall AD
performance. Fused explicit operators benefit from known fixed design.
Both runs compared all 768 parameter points across ordinary O2/O3 and
nested-AD O3 builds; maximum absolute errors across the first run were
2.23e-11 value, 3.28e-11 gradient, 3.93e-10 HVP. Gradient and mixed primal
and gradient are bitwise equal for the tested points. The final rerun
confirmed the qualitative comparisons; times fluctuate, especially
single preparation measurements. The reserved numerical workspace for
four parameters is 144 bytes gradient and 352 bytes mixed; active-scale
normal uses 176 and 432 bytes. Fixed data at 5000 rows is 200000 bytes,
separately from plan metadata (392 or 464 bytes). These are reserved
buffer capacities, not total process RSS.

## Reproduction

```sh
lake build AxiomAD
python3 scripts/run_research_audit.py --mathlib ../mathlib4 \
    --output ../axiomad-round49-audit --case-filter round49 --jobs 2 --timeout 7200
cargo test --locked --offline --release --manifest-path research/runtime/rust/Cargo.toml
cargo run --locked --offline --release --example v4_glm_bench --manifest-path research/runtime/rust/Cargo.toml
```

Optional Linux Stan comparison (requires the pinned BridgeStan and CmdStan
source trees, executable stanc, and C++ build prerequisites):

```sh
bash research/runtime/stan/build_v4_glm.sh /path/bridgestan-2.9.0 \
    /path/cmdstan-2.40.0 /path/stanc /path/new-benchmark-build
cargo run --locked --offline --release --example v4_glm_bench \
    --manifest-path research/runtime/rust/Cargo.toml -- /path/new-benchmark-build
```

The build script refuses an existing output directory to avoid stale
objects. It records compiler invocations and artifact hashes. The local
validation used equivalent individual make invocations; the consolidated
script was syntax-checked, not run as a separate clean build. Portable
runtime CI includes native-only benchmark output on manual dispatch.

Next: optimize logistic kernel and active-normal directional scores,
verify automatic GLM lowering and data-only compression, bind the native
schedule to the reference, add explicit SIMD and mixed precision.
