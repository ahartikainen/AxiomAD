# Round 53: blocked SIMD Bernoulli and rounded Horner contracts

## Native design

`Plan::with_blocked_logit()` consumes a prepared shaped V4 plan. It
rearranges only active, ungrouped Bernoulli-logit matrices of widths
1, 2, 3, 4 and 8. Each full eight-row block stores its columns
contiguously; a short final block stays row-major. The conversion is
idempotent and uses a fixed 64-element stack scratch array. It retains
no extra matrix, changes neither the arena layout nor the output
registers, and composes with the existing explicit grouping and
optimization preparation paths. All other operations keep their old
layout. Reference execution reads the packed matrix in original row
order; reference workspaces remain the default.

When also explicitly selecting `LogitKernel::ExperimentalPolynomial`,
AVX2 and AVX-512 perform the predictor, signed-margin likelihood, score,
curvature, and per-column score products across observations. AVX2 uses
two four-lane packets per block; AVX-512 uses one eight-lane packet.
The Round 52 packet polynomial implementation is factored into shared
helpers. Directional tangents are propagated analytically through the
same predictor and score operations. No FMA or approximate likelihood
clipping is added. An out-of-range or nonfinite predictor/jet uses
scalar reference code for the packet; short tails are scalar too.

Unlike the row-major polynomial path, the blocked polynomial path
reassociates observation reductions. It therefore changes rounding
order and may change overflow/rejection behavior on cancellation-prone
inputs. It is not a bitwise-compatible, universally certified, or
posterior-correctness-preserving rewrite. Fix the numerical policy for a
sampling run. Unsupported CPU/features/widths retain existing fallbacks.

## Matched benchmarks

Rust 1.100.1 release, optional AVX-512 feature. Same executable, four
coefficients, 64 points, nine repetitions, varying observations. Stan
2.40.0, BridgeStan 2.9.0, stanc --O1, C++ -O3 -march=native for the
first-order comparator, reused from Round 52. Nested-AD Stan comparator
is ordinary -O3, not CPU-native. Table entries in microseconds, warmed
median. Timing runs before the proof rebuild.

| N | AVX2 row | AVX2 blocked | AVX512 row | AVX512 blocked | Stan native (paired AVX512 blocked) |
|--:|--:|--:|--:|--:|--:|
|100|1.3256|1.1583|1.0533|0.6867|0.8329|
|1000|13.1575|9.6357|9.7309|4.9405|5.0561|
|5000|72.3565|48.5597|47.5362|24.2677|23.5876|

AVX-512 mixed value/gradient/HVP at 5000 rows: 68.2682 -> 35.3121 us;
AVX2: 97.4241 -> 55.2278 us. The larger AVX-512 first-order timings
are near the CPU-native Stan baseline; a 3% difference is not evidence
of a robust performance winner. All 4 x 3 x 64 paired parameter points
passed. Maximum absolute differences are recorded in the individual
CSV files. Gradient/mixed workspaces 144/352 bytes, fixed data 200000
bytes at 5000 rows, zero warmed Rust allocation calls. Blocked preparation
cost is recorded separately. No fresh native Stan HVP compilation.

Run from the Rust crate directory:

```sh
AXIOMAD_GLM_FAMILY=bernoulli_logit AXIOMAD_LOGIT_BACKEND=avx2 \
AXIOMAD_BLOCKED_LOGIT=1 cargo run --release --offline --example v4_glm_bench
AXIOMAD_GLM_FAMILY=bernoulli_logit AXIOMAD_LOGIT_BACKEND=avx512 \
AXIOMAD_BLOCKED_LOGIT=1 cargo run --release --offline --features avx512 \
--example v4_glm_bench
```

Unset `AXIOMAD_BLOCKED_LOGIT` for the row-major baseline. Select only a
supported backend. Rust default minimum remains 1.85, AVX-512 requires
1.89 or newer. CI benchmarks both layouts when available.

## Numerical verification scope

`BlockedReductionContracts.lean` states exact packed index bounds,
injectivity, decode, AVX2 lane indexing and commutation of exact packet
sums. `FloatSpecHornerContracts.lean` specifies the separate multiply/add
Horner schedule, carries supplied argument and coefficient error balls
through all model operations, and combines a separately justified
truncation bound and the final rounded power-of-two scaling. These are
FloatSpec unbounded-above rounding-model contracts: finite machine
overflow, actual coefficient encoding, range reduction, exact polynomial
identity/truncation instantiation, log argument/final operations and
Rust/LLVM/ISA correspondence still need independent admission. No universal
machine tolerance is established by these modules.

67 Rust tests in default debug/release and optional AVX-512 release;
three new tests cover supported/unsupported widths, multiple tail sizes,
924 composed graph/parameter cases (2772 backend evaluations on the test
host), scalar bitwise checks, grouped/inactive operations, idempotent
packing, rejection recovery and no allocations. Both strict Clippy
configurations passed. `AXIOMAD_BLOCKED_LOGIT=1` also selects the packed
path in `v4_logit_trace`; its 4620 sampled evaluations passed the same
independent 320-digit Decimal reference. Maximum relative error across
value, score and HVP: 4.428e-16. The checker validates layout and packet
width. This is sampled numerical testing, not a proof.

Both new modules passed strict compilation and local kernel auditing
using the existing compiled dependencies: six registered theorems in
each, 41 total local declarations, 27 theorem declarations including
generated helpers, no unexpected axioms and no local unsafe declarations.
The ordinary/optional registries have 2274/47 named theorems. The optional
FloatSpec runner now includes the Horner module. Its complete fresh
dependency audit has not been rerun in this environment.
