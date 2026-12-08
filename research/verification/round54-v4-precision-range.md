# Round 54: compact precision, range constants and blocked GLMs

## Scope

`Plan::into_float32(StoragePolicy::Exact)` consumes an admitted row-major
plan and retains one binary32 fixed-data arena, with the original schedule
and no retained binary64 data copy. `StoragePolicy::Round` explicitly
permits finite data quantization and reports changed elements, nonzero-to-zero
conversions and the maximum observed absolute change. Both policies reject
inexact raw discrete labels/counts and grouped counts/sums. Already packed
plans are rejected. The original binary64 default is unchanged.

`CompactPlan::workspace32(backend)` uses binary32 primal, derivative and
accumulator storage; `mixed32()` uses scalar binary32 directional jets.
`workspace64(backend)` and `mixed64()` widen compact fixed data to binary64
on load and keep all arithmetic and adjoints in binary64. The f64 input
interface is retained; f32 execution narrows inputs and directions and
rejects nonfinite conversions, including inactive inputs. These derivatives
approximate the original smooth model; they are not derivatives through the
quantization map. Binary32 libm transcendental accuracy is not certified.
Existing QR certificates do not certify a subsequently rounded factor.
There is no automatic precision selection or end-to-end posterior guarantee.

Separate `Plan::with_blocked_glm()` opt-in packs active fixed normal,
active log-scale normal and Poisson matrices at widths 1,2,3,4,8. It
retains row-major tails, supports both AVX2 and optional AVX-512, and
accumulates predictor values, scores and directional derivatives in lanes.
Poisson keeps scalar exp. Grouped and inactive paths remain unmodified.
SIMD reduction reassociation may change rounding and exceptional behavior.
The default row-major arithmetic remains available. No combined packed
binary32 likelihood path in this round.

```rust
use axiomad_v2::v4_bulk::{SimdBackend, StoragePolicy};
// plan is an admitted, unpacked V4 Plan.
let compact = plan.into_float32(StoragePolicy::Exact)?;
let mut gradient = compact.workspace32(SimdBackend::Scalar)?;
let (value, g) = gradient.gradient(&parameters)?;
// Or keep all arithmetic in f64:
let mut mixed = compact.mixed64();
let (value64, g64, hvp64) = mixed.hvp(&parameters, &direction)?;
```

## Reproduction

From `research/runtime/rust`:

```sh
cargo test --locked --offline --release
cargo run --locked --offline --release --example v4_precision_bench
AXIOMAD_GLM_FAMILY=normal_log_scale AXIOMAD_GLM_BACKEND=avx2 \
AXIOMAD_BLOCKED_GLM=1 cargo run --locked --offline --release --example v4_glm_bench
```

Unset the blocked switch for the baseline. An optional BridgeStan model
directory may be supplied as the example argument. AVX-512 requires the
existing `avx512` Cargo feature, Rust >=1.89 and supported hardware.
The precision benchmark uses exactly representable data and one parameter
point per size, nine timing repetitions. At 65536 vector elements the
reserved first-order workspace is 4718656/2359328 bytes for f64/f32;
fixed data is 524288/262144 bytes. At 50000 observations, fixed data is
2000000/1000000 bytes. Max sampled scaled errors |a-b|/(1+|b|) for f32
value, gradient and HVP are 6.0622e-5, 1.0016e-4 and 4.0263e-4. These
are observed errors, not bounds on other inputs. Widen-on-load is not
consistently faster than f64 storage. Precision timing predates the
separate blocked GLM addition; the benchmark uses only row-major kernels.

At 5000 observations (four coefficients), AVX-512 row-major -> packed
median gradient/HVP times in us: fixed normal 8.77/21.49 -> 2.60/4.70;
active-scale normal 13.35/46.07 -> 3.30/6.18; Poisson 36.32/63.48 ->
34.64/37.60. The same packed run measured Stan O3 gradient 13.06, 7.50,
68.34 us respectively. The fixed normal library is the prior ordinary O3
build; the GLM library is the CPU-native O3 build from round 52. Nested
AD libraries are not CPU-native builds. All benchmark runs checked the
matched parameter points, including value, gradient and HVP. Timings
are workload-specific and can vary with CPU frequency and load.

## Formal scope

`LogitRangeContracts.lean` registers 12 theorems: exact decoding of the
positive normal coefficient words, relative coefficient error bound,
14 exp and 16 log coefficient checks by kernel integer decision,
exact range constant decoding, rational enclosure of log 2, reciprocal
and split constant bounds, high-product significand bound and reduction
bounds. A Rust unit test binds the source literals to the audited words.
`FloatSpecRangePrecision.lean` registers seven theorems: exact dyadic
rounding, exact widening in the FLT model, high-part product exactness,
absolute rounding budget, rounded range selection and split reduction,
and valid scaling exponent. For 0 <= a <= 512 and an admitted truncation
k, the FloatSpec RNE model proves k <= 739, reduced-argument magnitude
<= 0.35 and absolute reduction error <= 3e-16. The FLT rounding model
is unbounded above; these are not universal finite IEEE/Rust/ISA
correspondence theorems. The integer-conversion premise, complete native
Horner/log-argument/final operation instantiation and overflow/error
admission remain open. No entire polynomial machine-error or sampling
accuracy guarantee is asserted.

Both modules passed strict fresh source compilation and kernel axiom
checks against previously compiled dependencies (66 local declarations,
48 local theorem declarations including generated helpers, 19 registered
named theorems, no unexpected axioms or local unsafe declarations).
The ordinary and optional registries have 2286 and 54 named theorems.
The runner includes both new modules; a full fresh historical or optional
dependency audit has not been rerun. Validation archive contains actual
benchmark CSVs and logs, proof audit records and native test logs.
