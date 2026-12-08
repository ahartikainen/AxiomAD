# Round 56: fixed-observation gamma/beta, storage budgets and rounded logit packets

## Scope

The new explicit `v4_probability::PreparedDensity` stores the observation count
and two compensated binary64 statistics. Gamma uses shape and **rate** (not
scale), positive observations and `(sum(log(y)), sum(y))`. Beta uses two
positive shape parameters, open-unit-interval observations and
`(sum(log(y)), sum(log1p(-y)))`. Empty datasets and nonfinite statistics are
rejected. All parameter-dependent normalizers are included. Both shape/rate
or shape/shape parameters may be active, and the density returns a value,
score and symmetric two-by-two curvature without retaining the observations.

The experimental parameter domain is [2^-20, 2^20], inclusive, for each
positive parameter. Log coordinates are admitted after exponentiation into
this same box. `Coordinates::LogWithJacobian` includes the positive-transform
Jacobian once for the parameter pair, not per observation. This is a
mathematical analytic score/HVP, not differentiation through rounded libm.
Gamma jets use recurrence to x >= 16 followed by eight Stirling terms and
their analytic derivatives. Beta's normalizer combines shifted Stirling terms
using log1p ratios to avoid subtracting three large log-gamma values. The
special-function asymptotic remainder, library transcendental and complete
native error bounds are **not** yet proved. Large-shape cancellation is
visible in the test maxima. This is a fixed-observation, shared-parameter
kernel, not a general elementwise varying-parameter density or CDF/quantile.

`v4_bulk::Op::FixedDensity { input, density, coordinates }` consumes a
length-two real vector. It caches the local score or score jet and composes
through the existing reverse seeds, folding and graph remapping. The new
operation requires binary64 computation, including in compact-storage plans;
binary32 computation rejects it at evaluation. Existing native defaults and
other likelihood kernels are unchanged. Explicit native graph integration is
not automatic Stan importer support.

## Storage policy

`plan.into_smallest_within(StorageTolerance { absolute, relative })` tries
binary16, bfloat16, binary32 and binary64. The binary64 fallback retains the
original words. It admits a changed finite word only if an outward upper
bound on |x-y| is <= a downward lower bound on atol+rtol*|x|. Exact words
are admitted immediately for valid tolerances. The sign of an original
zero is preserved; discrete observation/grouped counts stay exactly
representable. Bounds rely on binary64 round-to-nearest-even and gradual
underflow; overflow and uncertain comparisons are conservatively rejected.
`StoragePlan` also has the backward-compatible `ExactStoragePlan` alias.
Selection is global fixed-data storage only; it is not arithmetic precision
selection. Prepared density statistics stay binary64 in instruction metadata.
Convert after folding/grouping/QR and before packing. A previous QR
certificate does not certify the newly quantized factor. The tolerances
refer to the original stored words of the supplied plan, not an earlier
uncompressed dataset or its statistical output.

## Reproduction

From the repository root:

```sh
cargo test --locked --offline --release --manifest-path research/runtime/rust/Cargo.toml
cargo run --locked --offline --release --example v4_density_bench --manifest-path research/runtime/rust/Cargo.toml
cargo run --locked --offline --release --example v4_density_trace --manifest-path research/runtime/rust/Cargo.toml > density-trace.csv
python3 scripts/check_v4_density.py density-trace.csv
cargo run --locked --offline --release --example v4_storage_tolerance_trace --manifest-path research/runtime/rust/Cargo.toml > storage-trace.csv
python3 scripts/check_storage_tolerance.py storage-trace.csv
```

The density oracle requires Python mpmath (100 decimal digits); the storage
oracle uses only the standard library's exact Fraction arithmetic. The
manual portable-runtime workflow exports the benchmark and traces and runs
the storage oracle; the mpmath check is a separate local command, so the
existing offline native build does not acquire a new dependency. Remote CI
has not been rerun. The trace checker requires the complete fixture rather
than accepting a partial trace.

The complete trace contains 14 gamma-jet checks and 2737 evaluations for
each density, including positive/log/Jacobian coordinates, boundary
observations, recurrence boundaries and near-mode cancellation. All passed
at 1e-8 scaled error `abs(got-ref)/(1+abs(ref))`. Max observed scaled gamma
value/score/HVP errors: 7.904e-10 / 5.821e-10 / 5.052e-15. Beta:
3.537e-11 / 5.658e-13 / 2.052e-14. The rational storage fixture checked
59015 decisions, of which 23615 accepted, 13255 were conservative
rejections, and zero were false acceptances. Tests, not exhaustive machine
proofs. All 85 Rust tests passed default/AVX-512 debug/release, strict Clippy
passed both configurations (including examples), Python runtime tests 35/35,
and verification/checker harness tests 56/56. The native graph test includes
composed downstream reverse seeds and allocation-free invalid-input recovery.

## Proof scope

- `DensitySufficientContracts` (13 named theorems): exact normalized
  finite-sum compression, joint first derivatives, score directional
  derivatives with explicit real digamma derivative premises, beta
  normalizer recurrence, log-coordinate score and Jacobian identities.
  The existing gamma derivative library has separate trigamma results;
  the new score lemmas do not freshly discharge those premises.
- `StorageToleranceContracts` (2): exact outward admission and dot-product
  data-perturbation bounds. They do not prove the native outward rounding
  implementation or propagate the entire graph's errors.
- `FloatSpecLogitPacket` (8 optional): in the binary64 FloatSpec FLT RNE
  mathematical model, the rounded log1p denominator/division/square,
  concrete Horner word schedule, final products, reciprocal, score and
  curvature have explicit absolute bounds. For nonnegative true q and
  admitted qhat in [0,1.01] with |qhat-q| <= E, the four bounds are
  1e-14+E, 6e-16+E, 9e-16+E and 2e-15+2E respectively. The last three
  concern 1/(1+q), q/(1+q), q/(1+q)^2. The preceding exp packet theorem
  supplies a model-level E. Native conversion/ISA correspondence, proof of
  nonnegative/finite admitted qhat, final signed-margin subtraction,
  predictor/derivative products, reductions and complete end-to-end bounds
  remain open. The polynomial provider remains experimental and opt-in.

All 23 new named theorems passed fresh strict source compilation and kernel
axiom audits against already compiled dependencies. The three modules contain
78 declarations and 57 theorem declarations including private and generated
helpers. No unexpected axioms or unsafe declarations in the new modules.
Registered totals: 2308 ordinary + 77 optional FloatSpec = 2385. No full
fresh historical/optional dependency-closure rebuild is claimed.
