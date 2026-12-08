# Round 57: bounded special functions and proof-to-native inventory

## Native scope

`v4_special.rs` is an experimental binary64 provider. `v4_bulk::Op::Special`
accepts a scalar SSA register or a vector of three coordinates for a point
log density. The forward evaluator caches a local score, and the directional
path caches its tangent for the existing reverse mixed-mode accumulation.
No automatic importer lowering or native floating-point refinement is claimed.
The existing fixed-observation `PreparedDensity` path is unchanged. Compact
fixed data with binary64 computation is supported; an executed Special op in
binary32 computation is rejected. A finite fully constant special expression
may be folded before execution, and an invalid one is retained.

| Provider | Domain and derivatives |
|---|---|
| Point gamma / beta density | Two active positive parameters in [2^-20, 2^20], active observation on open support, finite result/score/Hessian, gamma rate-observation product finite positive. Gamma uses shape/rate, beta two shapes. |
| Gamma / log-gamma / polygamma | Positive arguments in [2^-20, 2^21]; polygamma orders 0--4, first and second argument derivatives, finite outputs. |
| Incomplete gamma | Unit rate, fixed shape in [1/16,4096], thresholds in [0,2^30], finite interior jets. Both tails and log tails. |
| Incomplete beta | Fixed shapes in [1/16,4096], thresholds in [0,1], finite interior jets. Both tails and log tails. |
| Gamma / beta inverse | Lower-tail probability strictly between 0 and 1, same shape domains. Finite derivative jets and numerical residual admission. |
| Standard normal | Threshold in [-40,40], finite probability/log-tail jets; inverse of standard lower-tail probability with finite derivatives. |
| erf / erfc | Argument in [-28,28]; inverse erfc on (0,2) with finite derivatives and residual admission. |
| Bessel J and I | Nonnegative integer order at most 32, argument in [-8,8], finite argument jets. |
| Bessel K | Fixed real order in [-8,8], argument in [0.5,8], finite Simpson quadrature of three moments. |

Endpoint `log_tails` values can be negative infinity; graph jets require finite
values and derivatives. Numerical gamma series and continued fractions use at
most 16384 iterations. Inverse routines bisect in ordered positive binary64
words, check a log-tail residual against `2e-10 * (1 + abs(log_target))`, and
reject unresolved/endpoint/nonfinite results. The resulting adjacent machine
words are not a certified mathematical root enclosure. The gamma/beta direct
hazard uses common-prefactor cancellation; central gamma and beta point
prefactors use algebraic centering. Bessel K uses finite Simpson quadrature,
not the proven rational enclosure algorithm. The Stirling approximations and
new log1pmx polynomial do not yet have native remainder/roundoff proofs.
CDF shape/order parameters are immutable; the active shape/rate derivatives
and inverse-shape jets in the mathematical references remain implementation
gaps. Gamma inverse has no dedicated existing certified reference identified.

## Proof-to-native coverage

`implementation-coverage.json` records a manually reviewed, scoped status for
all operation labels in `research/mathlib/cases.json`. The generated CSV joins
all case IDs and their exact registered proof scopes to native evidence and
remaining work. `missing_dedicated` means no callable implementation identified
in the reviewed native dispatches, not absence of all related code. `bounded`
and `building_blocks` do not mean full Stan overload coverage. Aliases count
as labels; one case can cover several labels and one label can have many cases.
The inventory is not a fresh audit or a claim that every proof proves a full
function. Priorities are a development choice, not theorem maturity levels.

| Status | Round 56 | Round 57 |
|---|---:|---:|
| available (scoped) | 18 | 18 |
| composed | 8 | 8 |
| bounded | 11 | 39 |
| building_blocks | 72 | 69 |
| missing_dedicated | 58 | 33 |

Priority-one missing native labels: Lambert W0/W-1, hypergeometric 2F1,
Owen T, log_sum_exp, softmax, log_mix and log_diff_exp. Priority-one bounded
areas also include active gamma/beta CDF shape jets, certified inverse beta,
scaled Bessel and native Stirling bounds. Other density, reduction, factorization
and solver labels have different proof scope and should be reviewed individually.

Generate or check the census (standard-library Python):

```sh
python3 scripts/build_implementation_inventory.py --output /tmp/axiomad-inventory
python3 scripts/test_implementation_inventory.py
```

## Numerical validation

```sh
cargo test --locked --offline --manifest-path research/runtime/rust/Cargo.toml
cargo test --locked --offline --release --features avx512 --manifest-path research/runtime/rust/Cargo.toml
cargo run --locked --offline --release --example v4_special_trace --manifest-path research/runtime/rust/Cargo.toml > special-trace.csv
# Optional independent oracle dependencies: mpmath and scipy.
python3 scripts/check_v4_special.py special-trace.csv > special-report.json
```

The 6262-row deterministic trace includes densities (individual Hessian rows
and cross terms), tail and log-tail jets, quantiles, higher polygamma and
Bessel jets. The independent oracle uses 80-digit mpmath for values and
analytic derivatives, with SciPy inverse locations and high-precision local
derivatives at those locations. Exact beta symmetry is used at equal shape
and threshold 1/2. Of 6262 rows, 6148 admitted rows passed all three field
checks with scaled error `abs(got-ref)/(1+abs(ref)) <= 1e-8`; 114 were explicitly
rejected (109 beta inverses, three inverse-erfc endpoints in the fixture, two
gamma overflows). Among rejected beta inverses, 72 had an independent endpoint
and 37 a finite independent location. Rejections are not accuracy successes.
Maximum observed scaled error 3.4725043368166284e-10 (beta log upper tail
second derivative). These are sampled numerical comparisons, not rigorous
bounds or universally certified admission. No new Stan or speed benchmark.

## Lean

`PointDensityContracts` adds seven named exact-real theorems: three-coordinate
point JVPs, the observation-score JVPs, centered gamma front with supplied
exact Stirling correction, and shared-prefactor/curvature identities. These
complement the fixed-observation score proofs from Round 56. The source
compiled strictly against existing dependency artifacts; the local kernel
audit examined 14 declarations including seven named theorems, no unsafe
declarations and no unexpected axioms. Registered totals: 2315 ordinary +
77 optional = 2392. No fresh entire historical proof closure was rebuilt.
Reference theorem maturity and native numerical implementation are separate.

The remaining obligations include native truncation and rounding proofs,
end-to-end gradient error propagation, joint active shape/rate CDF derivatives,
certified quantile enclosures, vector-valued special functions, wider parameter
domains, Stirling cancellation in shared fixed-data density paths, and Stan
importer integration. No remote CI rerun is claimed.

Local regression validation: 90 Rust tests passed in default debug and
release and AVX-512 release; strict Clippy passed both configurations.
Python runtime tests: 35 passed. Four selected proof/registry/inventory
harness suites: 21 passed. Final release trace is byte-identical to the
independently checked trace.
