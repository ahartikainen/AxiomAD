# Native benchmark ledger

## Round 11: structured V3

Reproduce from the repository root:

```sh
cargo run --locked --offline --release --example structured_bench --manifest-path research/runtime/rust/Cargo.toml
```

Linux x86_64, AMD EPYC 9V74, Rust 1.100.1, one execution thread. Diagnostic benchmark in the shared execution environment, not a controlled hardware study. Median of three preparations and seven warm timing batches, allocation included. Each run produces all six result vectors (value, JVP, parameter/input pullbacks and differentiated pullbacks); no process launches in timed execution. Prepared `Ordered` and `Reassociate` use identical inputs. Exact or near-exact reference results are checked before timing using absolute 1e-8 plus relative 1e-9 tolerance. Raw CSV and toolchain details accompany the validation archive.

| Operator | Size | Scalar prep ms | Ordered prep ms | Auto prep ms | Scalar us | Ordered us | Auto us | Scalar/auto |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| dense | 128 | 22.609 | 1.482 | 2.550 | 260.965 | 177.927 | 183.014 | 1.43x |
| diagonal | 192 | 10.871 | 2.889 | 2.985 | 241.944 | 301.878 | 15.376 | 15.73x |
| sparse | 192 | 8.833 | 2.881 | 4.537 | 276.114 | 300.222 | 18.388 | 15.02x |
| rank2 | 192 | 5.888 | 3.106 | 4.391 | 64.267 | 326.707 | 20.635 | 3.11x |
| kronecker | 144 | 3.957 | 1.635 | 2.265 | 176.422 | 170.740 | 28.393 | 6.21x |
| mixed | 160 | 4.113 | 2.048 | 2.605 | 25.968 | 210.826 | 29.529 | 0.88x |

| Operator | Ordered coefficients | Auto coefficients | Ordered terms | Auto terms |
|---|---:|---:|---:|---:|
| dense | 16512 | 16512 | 16512 | 16512 |
| diagonal | 37056 | 384 | 37056 | 384 |
| sparse | 37056 | 768 | 37056 | 768 |
| rank2 | 37056 | 960 | 37056 | 960 |
| kronecker | 20880 | 432 | 20880 | 3600 |
| mixed | 25760 | 640 | 25760 | 640 |

Automatic recognition succeeds for the diagonal, sparse, rank-2, Kronecker and mixed fixtures. The dense fixture remains dense. The mixed fixture is slower than V2 in this run because the scalar DAG already shares repeated subexpressions; it is much faster than the ordered dense vector path. Future planning should consider both strategies. No universal speedup, formal cost optimality, or memory-byte measurement follows from these numbers. Factor counts include all stored matrix coefficient occurrences and the final reduction; term counts count logical matrix terms, not processor instructions. A separate native regression executes a 10000 by 12000 explicit rank-one operator with 22000 stored factors and no dense materialization. No peak RSS or throughput is claimed for that regression.

Timing is not a CI correctness threshold. Manual workflow dispatch publishes a fresh CSV for future comparisons. Real Stan/PyTorch/JAX native comparisons, representative data, allocation counts, RSS and multiple hardware architectures remain open. See previous round reports for scalar/Python research results.


## Round 12: workspace, lane SIMD and structured replay

```sh
cargo run --locked --offline --release --example structured_next_bench --manifest-path research/runtime/rust/Cargo.toml
```

Linux x86_64, AMD EPYC 9V74, Rust 1.100.1, AVX2 detected, one thread.
Median of seven batches of 100 successful mixed-mode evaluations after five
warmups; all six outputs; preparation excluded. Allocator calls count alloc,
alloc_zeroed and realloc in the benchmark process. No process launches.

| Case | Median us | Allocator calls / 700 evaluations | Retained primal slots | Replay instructions |
|---|---:|---:|---:|---:|
| Fresh workspace + auto | 254.231 | 21700 | - | - |
| Warm workspace + scalar | 200.127 | 0 | - | - |
| Warm workspace + AVX2 | 178.324 | 0 | - | - |
| Chain full tape | 274.849 | 435400 | 19264 | 0 |
| Chain checkpoint block 17 | 425.108 | 737100 | 2176 | 300 |

First three rows: one 16x16 matrix, 4 outer batches, 64 inner lanes, square and
sum. Last two: 300 negation instructions on width 64. All results match the
corresponding scalar/full-tape reference. Checkpointing lowers retained primal
slots by 88.7%, but is slower and has more allocator calls on this example.
It does not establish a lower peak RSS, since coefficient/adjoint state,
capacity and allocator overhead are excluded. The zero-allocation result is
for warmed successful repeated execution of the same prepared plan.

The previous six-operator benchmark also reran successfully. Raw CSV in the
round 12 report gives warm structured times (us) 141.856 dense, 12.041 diagonal,
13.562 sparse, 15.137 rank2, 23.345 Kronecker, 14.857 mixed. Corresponding
legacy scalar times: 256.451, 248.440, 296.689, 74.830, 164.486, 27.675.
Do not treat differences between separate runs as controlled cross-version
speedups. No timing pass/fail thresholds or Stan speedup claim.

## Round 13 workspace diagnostic rerun

Linux x86-64, release Rust 1.100.1, AVX2 available; same diagnostic workload
as round 12, 700 warm evaluations, all six vectors. Timing excludes preparation.

| Case | Median us | Allocator calls / 700 evaluations | Retained primal slots |
|---|---:|---:|---:|
| Fresh auto | 224.903 | 21700 | - |
| Reused scalar | 179.373 | 0 | - |
| Reused auto | 135.982 | 0 | - |
| Chain full | 280.937 | 435400 | 19264 |
| Chain checkpoint 17 | 429.951 | 737100 | 2176 |

Within this run, auto is about 1.32x faster than scalar with the same reused
workspace. Do not infer cross-round SIMD speedups from separate measurements.
Checkpointing is slower and allocates more; slot counts are not peak RSS.
No measured Stan or sampler speedup yet. The optional BridgeStan harness
requires installed BridgeStan, NumPy and stanc3 v2.40.0, and a release cdylib.

## Round 14: Stan 2.40, absolute target and gradient-only profiling

Clang 17 `-O2`, BridgeStan 2.9 nested AD, Rust 1.100.1 release, synthetic regression data, one Linux x86-64 host. Timings are warm medians, include Python/C boundary except explicitly prepacked ABI calls, exclude compilation/preparation, and are not universal speedups. Stan calls retain Jacobians. All compared values/gradients/HVPs passed absolute/relative 1e-8 checks without an offset.

| N | Mode | Stan level | AxiomAD full-six µs | AxiomAD gradient µs | Stan gradient µs | Stan grad+HVP µs |
|---:|---|---|---:|---:|---:|---:|
| 12 | prepared-full | O0 | 9.67 | 5.14 | 6.53 | 15.87 |
| 100 | prepared-full | O0 | 16.32 | 10.30 | 7.57 | 25.31 |
| 1000 | prepared-full | O0 | 88.40 | 66.12 | 20.30 | 122.61 |
| 5000 | prepared-full | O0 | 412.33 | 308.50 | 69.36 | 563.89 |
| 5000 | prepared-full | O1 | 406.97 | 310.94 | 31.16 | 918.99 |
| 5000 | prepared-full | Oexperimental | 414.52 | 310.91 | 31.15 | 936.56 |

At N=5000 the original full-density six-vector phase medians were approximately 239 µs forward and 303 µs reverse; prepacked native ABI was 566 µs vs 581 µs including Python. Python packaging overhead is small at this scale. Stan uses vectorized density kernels and analytic partials (O1/Oexperimental also optimize the generated matrix representation). Prepared-full removes repeated log/inverse evaluation but retains primitive vector passes, memory traffic and residual computation. The first-order executor improves small models and avoids unnecessary second-order work, but remains slower than Stan on larger regressions. Fused likelihoods and verified sufficient-statistics/QR compression are the next targets.

## Round 37: ordered parameter-gradient kernels

One synthetic Stan model (`research/runtime/fixtures/bench/regression.stan`),
4 predictors, unconstrained sigma, complete normalized target including the
Jacobian, AxiomAD `prepared-full` with `Policy::Ordered`. Actual Stan 2.40.0
via BridgeStan 2.9.0, stanc `--O1`, Clang 17 `-O2`, stable Rust 1.100.1
release, AMD EPYC 9V74, single-thread execution. The raw-ABI timing uses
prepacked inputs and reusable output buffers on both sides; no compilation,
preparation, Python array packing or result conversion in timed calls. The
ctypes call and Python loop remain included. 128 moderate deterministic points
and 9 rotated warm timing batches per size; shared host with other build work.

| N | Round 36 us | Round 37 us | Stan O1 us | Round 36 / Round 37 |
|---:|---:|---:|---:|---:|
| 100 | 9.798 | 3.499 | 2.434 | 2.80x |
| 1000 | 135.172 | 22.029 | 6.342 | 6.14x |
| 5000 | 436.671 | 86.442 | 16.248 | 5.05x |

A second run with explicit binary hashes and compiler-level validation gave
2.70x, 5.00x and 4.68x respectively. Both runs passed bitwise equality against
the Round 36 release at all 384 points and tolerance 1e-8 absolute plus relative
against Stan, with no additive offset. First-run maximum absolute value and
gradient errors versus Stan were 1.31e-10 and 2.91e-10 respectively. The
initial exploratory O0 run is not an O1 comparison. No HVP or whole-sampler
speedup claimed. Times are not CI pass/fail thresholds.

The improvement is generic: pack fixed dense matrices once, retain row and
transpose accumulation order, batch lane finite checks, specialize negation,
square and scalar gathers, and write cotangent products directly into their
owned destination buffers. Fixed dense packing duplicates up to 8 bytes per
stored fixed coefficient (within the existing coefficient limit); logical
coefficient statistics do not count this extra storage. Finite checks are
still required before a successful ABI response. No FMA or fast-math options,
no density fusion, no reassociation, and no new accepted mathematical domain
are intended. The tests are not a formal machine refinement of these kernels.

Reproduce using the exact same fixture and compiled Stan model:

```sh
# Save the baseline library before updating the repository.
cargo build --locked --offline --release --lib --manifest-path research/runtime/rust/Cargo.toml
cp research/runtime/rust/target/release/libaxiomad_v2.so /tmp/baseline.so
# Apply the update and rebuild the candidate.
# Generate the Stan header explicitly at --O1 before compiling BridgeStan.
# This avoids accidentally reusing an --O0 --debug-mir header.
python research/runtime/bench_gradient_upgrade.py \
  --baseline /tmp/baseline.so \
  --candidate research/runtime/rust/target/release/libaxiomad_v2.so \
  --stan-model /path/to/regression_model.so --stanc /path/to/stanc \
  --stan-optimization O1 --output gradient-comparison.json
```

## Round 47: typed scalar V4 baseline

The matched fixed-scale four-parameter regression benchmark compares
vectorized V3, scalar V4 (packed and unpacked) and compiled Stan 2.40 O1.
At N=5000, median warm times were 47.9159 us (V3), 484.9140 us (V4 packed),
420.6954 us (V4 unpacked), and 12.4881 us (Stan O1). All tested derivatives
agree within tolerance; V4 packed/unpacked agree bitwise. Workspace reuse
reduces V4's reserved element-buffer capacity by 40.7%, but it does not
make V4 faster than V3. See [round 47](research/verification/round47-v4.md)
for the full scope and reproduction commands.

## Round 48: shaped bulk V4 and explicit fixed normal

See [round 48](research/verification/round48-v4-bulk.md) for precise
measurement scope, reproduction commands and full comparison. With four
parameters and 5,000 observations, warmed medians in us are V3 44.2762,
scalar V4 410.6462, bulk V4 32.3746, fused V4 8.2161, Stan O1 12.5757.
All 192 comparisons meet the tolerance. The fused workspace is 144 bytes
plus 376 bytes plan vector metadata and 200000 bytes fixed data (excluding
headers/allocator overhead). This is an explicitly selected kernel, not
an automatic Stan importer or general performance superiority claim.

## Round 49: four GLMs, C++ -O2/-O3 and nested AD

See [Round 49 benchmark protocol and results](research/verification/round49-v4-glm.md).
The ordinary BridgeStan gradient builds use stanc --O1 and distinct C++
-O2/-O3 model and bridge objects. A third -O3 build enables nested AD for
HVPs. All 768 matched points passed numerical checks. The fixed normal
and Poisson fused kernels were faster than the ordinary optimized Stan
builds at all tested sizes; active-scale normal and Bernoulli-logit lag
at larger sizes. The matched value/gradient/HVP comparison requires a
separate Stan gradient call plus its nested-AD HVP API. These are explicit
fixed-design kernels, not a general Stan speedup claim. See validation
archive for both timing runs, compilation commands and source hashes.

## Round 50: automatic fusion and augmented QR

See [round 50](research/verification/round50-v4-optimization.md). For four
coefficients and 5000 observations the optional QR plan retains five rows.
Final same-factor benchmark gradient medians (microseconds): fixed normal
V4 QR 0.0646, Stan O3 QR 0.2588, Stan O3 original 12.7384; normal log scale
V4 QR 0.1509, Stan O3 QR 0.3464, Stan O3 original 12.2646. Matched
value/gradient/HVP medians: fixed V4 QR 0.0935 vs Stan QR 1.1116; active
V4 QR 0.2415 vs Stan QR 2.1472. QR preparation and data certificates are
separately timed; performance against original-data Stan is mostly the
algorithmic compression benefit. The same-factor control applies the
original log-scale count correction and includes it in timing.

## Round 51: SIMD and immutable-data folding

See [round 51](research/verification/round51-v4-simd-fold.md). The same
seven-op shaped graph at 65536 elements takes 1110.61 us portable scalar,
623.54 us AVX2, and 601.49 us AVX-512 (final recheck). Explicit finite-value
checks account for much of the gain. Fixed N-by-16 data folded once at
N=32768: 412.02 -> 175.25 us warmed, 4194432 -> 262144 retained data bytes.
Bernoulli-logit at N=5000: Round 50 131.97 us -> Round 51 119.17 us gradient;
Stan O3 73.73 us. Combined value/gradient/HVP 190.34 -> 156.79 us.
Measurements are matched workload-specific, not universal speedups.

## Round 52: experimental polynomial SIMD, CPU-native Stan and grouping

See [round 52](research/verification/round52-v4-logit-grouping.md). At 5000
observations, Bernoulli gradient reference 125.00 us, experimental AVX2
77.03, AVX-512 48.24, ordinary Stan O3 82.38. The stronger Stan GLM O3
`-march=native` benchmark measured 29.19 us vs V4 AVX-512 49.67 in its
matched run; Stan remains faster. This is not a native HVP build. Exact-data
aggregation on 100000 observations with 64 repeated predictor rows reduces
retained numeric data from 4 MB to 3072 B; direct/grouped median gradient
Bernoulli 1998.41/1.39 us and Poisson 791.86/0.54 us. These are intentionally
repetitive data and algorithmic savings, not general engine speedups. No
matched grouped Stan comparison was run.

## Round 53: blocked SIMD Bernoulli

See [round 53](research/verification/round53-v4-blocked-logit.md). Same
benchmark binary, row-major/blocked switches, four coefficients. At 5000
observations AVX2 gradient 72.36 -> 48.56 us, mixed 97.42 -> 55.23 us;
AVX-512 gradient 47.54 -> 24.27 us, mixed 68.27 -> 35.31 us. Paired
CPU-native Stan gradient 23.59 us; close to blocked AVX-512, not a robust
winner. No CPU-native Stan HVP measurement. The layout is opt-in and
reassociates observation reductions. Fixed data and workspace sizes
are unchanged; zero warmed Rust allocations in the benchmark.

## Round 54: compact precision and blocked normal/Poisson

See [round 54](research/verification/round54-v4-precision-range.md).
Row-major f32 storage and arithmetic vs f64 on exactly representable data,
AVX2: 65536-element vector gradient 593.07 -> 457.04 us, 50000-row
normal 134.47 -> 116.08 us, Bernoulli 996.31 -> 670.37 us, Poisson
359.51 -> 249.65 us. This initial precision benchmark uses stable
reference likelihoods and predates the separate blocked GLM addition.
Numerical storage/workspace halves when both use f32. On-load widening
is not always faster. Maximum sampled scaled HVP error 4.0263e-4.
At 5000 rows AVX-512 row-major -> packed gradient/HVP in us: fixed
normal 8.77/21.49 -> 2.60/4.70, active-scale normal 13.35/46.07 ->
3.30/6.18, Poisson 36.32/63.48 -> 34.64/37.60. Matched Stan O3 gradient
13.06, 7.50, 68.34 us respectively (ordinary O3 fixed normal, CPU-native
O3 GLM). Single-host sampled timings; no universal speedup claim.

## Round 55: compact blocked precision

See [round 55](research/verification/round55-v4-compact-precision.md).
336 isolated matched configurations of active-scale normal, Bernoulli and
Poisson, with 100 through 50000 observations, four coefficients, nine timing
repetitions. At 50000 rows the fixed-data arena is 2 MB (f64), 1 MB (f32),
or 0.5 MB (f16/bf16). AVX2 packed f64/f64 -> f32/f64 gradient medians in us:
normal 52.31 -> 47.81, Bernoulli 1068.79 -> 659.44, Poisson 240.05 -> 239.82.
Packed f32/f32: 110.93, 412.43, 197.46 us respectively. Wide accumulation
and decode overhead can outweigh SIMD or storage savings. The Bernoulli
reference f64 path is row-major, not the faster experimental polynomial;
no new Stan comparison. Data are exactly representable in all formats;
errors versus f64 are sampled, not certified end-to-end bounds. The clean
isolated run replaces incomplete earlier timing files.

## Round 56: shared-parameter gamma and beta

Portable binary64 `PreparedDensity` with two active parameters, 64 rotating
parameter points, nine timing repetitions of 20000 warmed value/gradient/HVP
calls, includes the normalized density and two-component HVP. Preparation
reads the original fixed observations; evaluation retains only a 32-byte
prepared density object on this 64-bit build. No Stan comparison.

| Model | Observations | Preparation (us) | Value + gradient + HVP (us) |
|---|---:|---:|---:|
| Gamma | 100 | 1.193 | 0.150 |
| Gamma | 1000 | 11.539 | 0.151 |
| Gamma | 100000 | 1157.046 | 0.152 |
| Beta | 100 | 1.822 | 0.489 |
| Beta | 1000 | 16.787 | 0.470 |
| Beta | 100000 | 1513.267 | 0.486 |

These timings measure the direct prepared density API, not a whole V4 graph.
They demonstrate the observation-count-independent cost after sufficient
statistics preparation, not a general AD-engine speedup. See
`research/verification/round56-v4-density-logit.md` for scope and checks.
