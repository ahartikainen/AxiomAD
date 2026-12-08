# Round 52: experimental SIMD Bernoulli and exact repeated-row grouping

## Stan source investigation

The locally pinned Stan 2.40.0 source uses
`stan/math/prim/prob/bernoulli_logit_glm_lpmf.hpp` with Eigen 5.0.1.
It evaluates the predictor using a matrix product, forms signed margins,
uses array `exp` and `log1p`, applies tail approximations at +/-20 and
accumulates analytic scores using a transposed matrix product. The bundled
Eigen `Eigen/src/Core/arch/Default/GenericPacketMathFunctions.h` implements
a double exponential packet via range reduction and rational interpolation.
SSE/AVX/AVX512 packet traits advertise log1p. These mechanisms explain the
opportunity for SIMD; no profiler attribution to each individual operation
is claimed. At the positive tail the likelihood/score approximations are
first-order in exp(-m); at the negative tail the omitted correction is
log(1+exp(m)). The existing Stan benchmark was stanc --O1, C++ -O3 without
-march=native. The additional CPU-native build below is much faster.

## Implementation and scope

- `Plan::workspace_with_logit_kernel(backend, LogitKernel::ExperimentalPolynomial)`
  and `mixed_workspace_with_logit_kernel` explicitly opt in to an x86 packet
  approximation. Existing workspace constructors use the reference provider.
  Fixed widths 1, 2, 3, 4 and 8 use packets of 4 (AVX2) or 8 (AVX-512)
  when supported. Other widths, scalar mode, inactive GLMs, incomplete tails,
  or any packet containing a nonfinite jet or a predictor outside [-512,512]
  use the stable original implementation. No clipping or Stan cutoff is
  introduced. This is not a generally vectorized transcendentals library.
- Reduce exp(-abs(eta)) with k=floor(abs(eta)*log2(e)+0.5), split ln(2),
  r=k*ln(2)-abs(eta); evaluate degree-13 exp polynomial and scale by 2^-k.
  Log1p(q) uses t=q/(2+q), 16-term odd-power series in t. Floating-point
  coefficient representations, range reduction and Horner errors remain
  separate obligations; the approximation uses analytic target derivatives,
  not derivatives of the rounded polynomial program. No reassociated
  horizontal reductions or explicit fused multiply-adds are introduced.
  Both first-order and mixed evaluation use the same local approximation
  when requested. A reference workspace and an experimental workspace
  are not guaranteed bitwise equivalent. Do not mix policies within a
  statistical sampler without a separately justified sampling contract.
- `Plan::prepare_grouped` is a separate opt-in preparation path for fixed
  Bernoulli and Poisson GLMs. First admit the original plan. Group bit-identical
  design rows (signed-zero encodings remain distinct), count rows and sum
  observations with exact u64 arithmetic, keep the first-occurrence order.
  Counts and sums fit exactly into binary64 at the admitted resource limit.
  Only replace a GLM if its retained numeric data shrink. No arbitrary
  approximate row matching, no dynamic intercept or active design grouping.
  The existing optimization options and prepare_optimized API are unchanged.
  The count/sum form is algebraically equivalent up to fixed data constants;
  rounding and exceptional behavior can differ, particularly after
  regrouping large cancelling sums. The grouping is not a certified native
  rewrite yet. Grouped kernels use the ordinary scalar libm provider.

## Proof and testing scope

`LogitPolynomialContracts.lean` contains 20 named theorems: exact-real
exp series error on |r|<=0.35 (absolute <=1e-16), exp range reduction,
log1p series transformed argument and tail bound (<=t/1e14), Lipschitz
bounds on logistic score branches and curvature, exact grouped Bernoulli
and Poisson values, scores and derivatives, stable grouped formulas and
integer total bounds. Strict compilation and loaded-module kernel audit
passed: five modules, 213 declarations, 139 theorem declarations. New
module: 43 declarations, 36 theorem declarations, no unsafe declarations.
Only the existing generated Expr constructor-tag implementation is unsafe
in the dependency closure. No unexpected axioms. The dependency artifacts
from Rounds 49/51 were reused; a fresh complete historical rebuild was not
performed. The exact truncation theorems do not constitute a universal
floating-point tolerance, IEEE instruction refinement or posterior guarantee.

The independent `v4_logit_trace` / `check_logit_trace.py` uses exact
binary64 words and 320-digit Decimal evaluation. 2,310 points per backend,
including positive/negative logits, both labels, range-reduction boundaries
and small tails; max relative errors across value, score and HVP on AVX2
[2.365e-16,1.835e-16,2.925e-16], AVX-512
[4.337e-16,3.468e-16,4.428e-16]. These are sampled identical-row packets;
separate native tests cover different lanes and tails, nonfinite rejection,
large counts, signed zeros, gradient/HVP agreement and grouping. The
Decimal checker is independent numerical testing, not an interval proof.

## Benchmarks

All measured on the available x86-64 CPU with Rust release profile.
For the original four-coefficient Bernoulli data (64 points, nine reps,
median warm us per value/gradient evaluation), the first paired-by-dataset
runs are in `glm-reference.csv`, `glm-avx2.csv`, `glm-avx512.csv`.
At N=5000: reference 125.0001, AVX2 77.0314, AVX-512 48.2425, ordinary
Stan O3 82.3790 (same run as AVX-512). Timing runs are separate, not an
interleaved scalar/AVX2/AVX512 factorial comparison. All matched numerical
comparisons in each of the three complete 768-point GLM suites passed.
Stan native GLM O3 build (-march=native, stanc --O1) compared on the same
Bernoulli data: N=100 0.9011 us vs V4 AVX-512 1.0992; N=1000 6.3440 vs
10.8900; N=5000 29.1868 vs 49.6681. The nested AD binary was unchanged
and is NOT CPU-native. No comparison to an optimized CPU-native HVP
build is claimed. Native Stan remains faster for first-order at all sizes.
This fourth run used the final tail loop and a Bernoulli-only filter.

The grouped benchmark is intentionally favorable to aggregation: 64
unique predictor rows in datasets of 1000, 10000 and 100000 rows. Different
responses can share a row. At 100000 rows, direct vs grouped median warm
gradient us: Bernoulli 1998.4117 vs 1.3921; Poisson 791.8625 vs 0.5399.
Fixed numerical data 4000000 -> 3072 bytes. The entire graph and output
mathematics are unchanged in exact arithmetic, but this is an algorithmic
benefit of repetitive data, NOT general engine speed or an exclusive
feature compared to Stan. No matched grouped Stan timing is claimed.
Preparation costs separately reported; grouping is disabled without a
storage improvement. All 192 grouped benchmark parameter points matched
values, gradients and HVPs within benchmark tolerances. Allocator behavior
for warmed grouped evaluations is tested separately.

## Reproduction

```sh
cargo test --locked --offline --manifest-path research/runtime/rust/Cargo.toml
cargo test --locked --offline --release --features avx512 --manifest-path research/runtime/rust/Cargo.toml
cargo run --locked --offline --release --example v4_grouped_bench --manifest-path research/runtime/rust/Cargo.toml
cargo run --locked --offline --release --features avx512 --example v4_logit_trace --manifest-path research/runtime/rust/Cargo.toml > logit-trace.csv
python3 scripts/check_logit_trace.py logit-trace.csv
AXIOMAD_GLM_FAMILY=bernoulli_logit AXIOMAD_LOGIT_BACKEND=avx2 cargo run --locked --offline --release --example v4_glm_bench --manifest-path research/runtime/rust/Cargo.toml -- /path/to/stan-binaries
AXIOMAD_GLM_FAMILY=bernoulli_logit AXIOMAD_LOGIT_BACKEND=avx512 cargo run --locked --offline --release --features avx512 --example v4_glm_bench --manifest-path research/runtime/rust/Cargo.toml -- /path/to/stan-binaries
python3 scripts/run_research_audit.py --mathlib ../mathlib4 --output ../round52-audit --case-filter round52 --jobs 1 --timeout 7200
```

Remove the path for native-only timing. Remove the environment variables
for the original reference benchmark. Optional AVX-512 requires Rust
>=1.89 and an admitted CPU/OS; default design MSRV remains 1.85. Tests
used Rust 1.100.1, Linux x86-64, not other platforms. To repeat the stronger
Stan benchmark, first build the original six binaries with the Round 49
script. In a separate fresh directory copy the five non-GLM-O3 model
binaries (or link them), then build a fresh GLM O3 model and bridge object:

```sh
# Set BS, STAN, STANC, OUT and BASE to absolute directories/paths.
mkdir "$OUT"
for f in "$BASE"/*_model.so; do
  case "$(basename "$f")" in glm_o3_model.so) ;; *) ln -s "$f" "$OUT/" ;; esac
done
cp "$BASE/glm_o3.stan" "$OUT/glm_o3.stan"
cd "$BS"
make -j1 "STAN=$STAN/stan/" "STANC=$STANC" CXX=clang++ O=3 STANCFLAGS=--O1 \
  CXXFLAGS_OPTIM=-march=native "BRIDGE_O=$OUT/bridge_native_o3.o" \
  "$OUT/glm_o3_model.so"
```

The Portable runtime workflow exports optional packet traces and grouped
benchmarks. No FloatSpec changes or new dependencies. Remaining work:
SoA/blocked coefficient layout and SIMD predictor/score reduction,
formal machine approximation bounds (including constants and rounded
range reduction), grouped native refinement and composed numerical bounds,
float32/mixed precision, importer integration, wider Stan comparison.
