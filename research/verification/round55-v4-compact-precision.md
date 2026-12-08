# Round 55: compact blocked kernels and rounded packet budgets

## Scope and usage

The existing binary64 row-major executor and explicit experimental binary64
polynomial provider remain unchanged in their default behavior. Compact
plans now support binary32, IEEE binary16 and bfloat16 fixed data with
binary32 or binary64 computation, including gradients and directional
Hessian-vector products. Convert an admitted **unpacked** plan first, then
optionally pack supported active fixed-design likelihoods. Fold/group/QR
before conversion. A certificate for a binary64 QR factor does not certify
its subsequently quantized replacement.

```rust
use axiomad_v2::v4_bulk::{SimdBackend, StoragePolicy};
// plan is an admitted, unpacked V4 Plan.
let compact = plan.into_float16(StoragePolicy::Exact)?
    .with_blocked_glm().with_blocked_logit();
let mut gradient = compact.workspace64(SimdBackend::Avx2)?;
let (value, g) = gradient.gradient(&parameters)?;
let mut mixed = compact.mixed32_with_backend(SimdBackend::Avx2)?;
let (value32, g32, hvp32) = mixed.hvp(&parameters, &direction)?;
```

`into_bfloat16` and `into_float32` use the same API. `into_smallest_exact`
returns `ExactStoragePlan::{Binary16,BFloat16,Float32,Float64}`; callers
choose a workspace after matching the variant. It selects a global fixed
storage format, prefers binary16 to bfloat16 at equal size, and tests exact
binary64 word round-trip including signed zero. This is not tolerance-based
arithmetic precision selection. `StoragePolicy::Round` is explicitly
lossy and reports changes; nonfinite/overflowing conversions and inexact
raw discrete or grouped counts are rejected. Half conversions round directly
from f64, not through f32. No native half arithmetic is introduced.

Compact GLMs pack the matrix in place in the typed numerical allocation,
retaining row-major tails and scalar fallback for unsupported widths or
CPUs. Compact Bernoulli and Poisson use stable scalar library transcendental
functions, not the experimental binary64 polynomial. CPU-gated F16C and
integer-lane bfloat16 decoding widen data without retaining another matrix.
Binary64 arithmetic keeps binary64 accumulators; packed AVX2 binary32
arithmetic widens local f32 lane terms before accumulating in f64 and rounds
local results back to f32. General graph arithmetic and adjoints remain f32.
The optional AVX-512 backend uses admitted AVX2 eight-lane kernels for compact
binary32 GLMs where available, not a sixteen-lane native f32 GLM. Reduction
reassociation may change rounded and exceptional behavior. The f64 parameter
interface narrows values and directions in f32 execution. These are derivatives
of the smooth numerical model, not derivatives through quantization.

## Reproduction and measurements

From `research/runtime/rust`:

```sh
cargo test --locked --offline --release
cargo run --locked --offline --release --example v4_compact_blocked_bench
cargo run --locked --offline --release --features avx512 --example v4_compact_blocked_bench
cargo run --locked --offline --release --example half_storage_trace > half-trace.csv
python3 ../../../scripts/check_half_storage.py half-trace.csv
```

Optional AVX-512 requires Rust >=1.89 and compatible hardware. The benchmark
uses exactly representable data and directions, one parameter point per
family/size, nine timing repetitions. An isolated final run pinned to one CPU
completed all 336 configurations. The initial incomplete timing files are
excluded. At 50000 observations, four coefficients (plus log-scale for
normal), AVX2 packed gradient times in us for f64/f64, f32/f64, f32/f32,
f16/f32 and bf16/f32 storage/computation respectively:

| Model | f64/f64 | f32/f64 | f32/f32 | f16/f32 | bf16/f32 |
|---|---:|---:|---:|---:|---:|
| Active-scale normal | 52.31 | 47.81 | 110.93 | 142.11 | 86.61 |
| Bernoulli | 1068.79 | 659.44 | 412.43 | 478.31 | 415.17 |
| Poisson | 240.05 | 239.82 | 197.46 | 300.71 | 205.83 |

Fixed data are 2 MB, 1 MB or 0.5 MB. f32 workspace storage halves the
numerical workspace but does not make all kernels faster; f64 widening
and half decoding can cost more than saved memory traffic. The f64 reference
Bernoulli provider stays row-major even with the packing option; compact
Bernoulli uses packed predictions/reductions and reference transcendental
calls. This is not a comparison with the fastest prior polynomial path or
Stan. Max sampled scaled errors |a-b|/(1+|reference|) for f32 value, gradient,
HVP were 6.0622e-5, 1.0016e-4, 4.8592e-5; for f64 1.4361e-13, 1.4755e-13,
1.9102e-13. These are observed errors, not bounds on other inputs.

## Formal scope

`CompactStorageContracts` proves nearest-even quotient error/tie behavior
and sound exact candidate selection, with three selection theorems. It
models candidate round-trip words, not universal Rust bit-shift correctness.
`FloatSpecCompactPrecision` proves dyadic widening in the FLT model,
composable local f32 -> f64 accumulation and final f32 narrowing. It covers
an ordered sequence of exact local terms, not yet the complete native packet
partition, upstream product/derivative evaluation or finite overflow checks.
`FloatSpecPacketBudget` proves a uniform rounded Horner invariant using
explicit checked binary64 coefficient words, prior exact polynomial
truncation and rounded range reduction. For admitted a in [0,512] and the
specified integer truncation k, the absolute exp(-a) model error is bounded
by the final rounding budget plus (41/10^16)/2^k. This is not a universal
Rust/LLVM/ISA theorem: integer conversion, finite machine bounds, the log1p
argument/polynomial, reciprocal and full score/error propagation remain open.

All 22 new named theorems passed strict fresh compilation and a local
kernel audit against previously compiled dependencies (107 declarations,
58 theorem declarations including generated helpers, no unexpected axioms).
The single flagged unsafe declaration is generated Choice.ctorIdx._impl.
The independent Fraction checker passed 174148 native records (all 65536
raw words per format and 43076 sampled narrowing inputs total). Rust
midpoint and adjacent-input tests cover both signs, finite rounding cells,
and overflow; these are tests, not proofs of all f64 inputs. No historical
corpus rebuild or fresh full optional dependency-closure rebuild is claimed.
