# Round 51: signed-margin Bernoulli, SIMD lanes, immutable-data folding

## Implementation

- Bernoulli-logit uses a signed margin, one exp, log1p and reciprocal per
  lane. Stable small-tail scores avoid subtracting from one. The directional
  score is evaluated from analytic curvature; there is no approximate libm
  replacement. Fixed widths dispatch the Bernoulli kernel outside the loop.
- V4 binary64 first-order workspaces automatically admit a supported backend
  (AVX-512 when built and detected, otherwise AVX2, otherwise portable scalar).
  `Plan::workspace_with_backend(SimdBackend::Scalar)` and the corresponding
  AVX2/AVX-512 variants allow explicit selection. Unavailable backends return
  an error. The private CPU-feature token is required by safe lane wrappers.
  Full chunks use unaligned loads/stores; the scalar tail handles leftovers.
  Addition, subtraction, multiplication, scale, scaled accumulation,
  product accumulation and exponent-based finite checks have explicit SIMD
  paths. Reduction order is unchanged, and no FMA is introduced. Mixed-mode
  execution stays portable. Optional `avx512` requires Rust >= 1.89; default
  remains compatible in design with the crate's Rust 1.85 MSRV. The actual
  tests in this round used Rust 1.100.1, not Rust 1.85 or other OS/architectures.
- `Plan::prepare_optimized` now folds finite immutable constant-origin
  expressions after normal fusion and QR. All runtime input registers,
  even inactive ones, are treated as changing. Folding checks both ordinary
  and zero-direction dual evaluation, requires finite matching primal bits
  and numerical zero tangent, and replaces the result with a constant.
  Dead fixed nodes can be removed; dead dynamic and invalid fixed operations
  remain to preserve eager rejection. A rejected rewrite retains the admitted
  pre-fold plan. The optimization report separates fixed-data folding from
  prior fusion/compression. `prepare` bypasses graph rewrites. Signed zero
  in the tangent of a folded constant is not promised to be bit-identical;
  the numerical tangent is zero. These contracts assume a consistent normal
  floating-point environment and the same arithmetic provider between
  preparation and evaluation.

## Proof scope

`BulkOptimizationContracts.lean` adds 18 named theorems: signed-margin
value, score, curvature, analytic derivatives and range properties;
scalar exact-real fixed-origin expression independence and folding,
including derivative preservation; pointwise lane splitting and chunk/tail
bounds. Strict compilation and a local declaration/axiom audit of the new
module passed (106 declarations, 57 theorem declarations, 18 registered).
A separate import audit of the four compiled modules checked 170 declarations
and 103 theorem declarations. All use only the permitted foundational axioms.
The one unsafe Lean declaration is the generated `Expr.ctorIdx._impl`.
The fresh dependency-closure rebuild did not finish in the local time budget;
its first dependency passed. The targeted audit reused the pinned Round 49
compiled dependency modules. This is not a full historical rebuild. Native
ISA/Rust/LLVM correspondence, pointer-schedule refinement, machine libm
error bounds, shaped graph-wide rewrite proof and universal eager-rejection
preservation remain open. No automatic output tolerance or posterior
correctness guarantee is made.

## Benchmarks

Same container, Rust release profile, existing pinned Stan 2.40 / BridgeStan
2.9 binaries (stanc --O1, C++ -O2 and -O3, nested AD build). Round 50 baseline
binary was preserved before modifying the source. 64 parameter points per
family/size, nine timing repetitions. All 768 matched points pass, with
separate same-factor QR and original-data comparisons retained. For
Bernoulli-logit the final N=5000 medians are 119.1653 us gradient and
156.7857 us value/gradient/HVP vs Round 50's 131.9729 and 190.3418 us
(see CSV for full precision). Stan O3 gradient 73.7274 us. The observed
first-order gain is modest; no universal speedup or libm error claim.

The new SIMD benchmark is the same seven-op shaped graph for all backends.
At N=65536, first run 1095.3971 us scalar, 630.8775 us AVX2, 587.3094 us
AVX-512; final recheck 1110.6081, 623.5379, 601.4936 us respectively.
Bitwise comparisons against the portable backend passed on these inputs.
Portable scalar means no explicit intrinsics; the compiler may auto-vectorize.
The largest improvement came from the finite checks. No change in horizontal
reduction order. Performance is CPU, workload and memory dependent.

The fixed-data benchmark uses a fixed N-by-16 matrix and immutable vector,
followed by an active vector dot product. Using the scalar backend for both
plans isolates the transformation. At N=32768, final recheck direct
412.0192 us vs folded 175.2506 us; retained data 4194432 vs 262144 bytes.
One-time preparation 1462.6750 vs 7182.0010 us (single noisy measurements,
not a robust preparation benchmark). Fixed data no longer used elsewhere are
not retained. Workspace numbers exclude allocator and object overhead.

## Reproduction

```sh
cargo test --locked --offline --manifest-path research/runtime/rust/Cargo.toml
cargo test --locked --offline --release --features avx512 --manifest-path research/runtime/rust/Cargo.toml
cargo run --locked --offline --release --features avx512 --example v4_simd_fold_bench --manifest-path research/runtime/rust/Cargo.toml
cargo run --locked --offline --release --features avx512 --example v4_glm_bench --manifest-path research/runtime/rust/Cargo.toml -- /path/to/stan
python3 scripts/run_research_audit.py --mathlib ../mathlib4 --output ../round51-audit --case-filter round51 --jobs 1 --timeout 7200
```

Remove `--features avx512` for the default build. The optional AVX-512
backend can only execute on a CPU/OS with the corresponding feature enabled;
otherwise the portable/AVX2 path is used. No new external dependencies or
FloatSpec changes are required. The Portable runtime workflow runs the
optional tests on a sufficiently recent Rust version and exports available
backend benchmarks. Remote CI has not yet been rerun. Grouping repeated
predictor rows, mixed-precision and native schedule refinement are future work.
