# Development status

Historical round 11 baseline: round 10, commit `791249d0628c5bbe5039c64e2554c0487d7b8f09`. Core v0.2.0 exact library remains compatible. Round 11 is the initial structured native V3 research increment. Status labels describe a bounded deliverable, not completion of the full roadmap phase.

| Batch step | Status | Evidence / remaining work |
|---|---|---|
| 1 Audit and baseline | Established | Existing Python tests and native V2 checks reproduced; rational-vs-binary64 staging distinction recorded |
| 2 Persistent tracking | Established | Roadmap, status, architecture, verification, decisions, benchmarks and CI |
| 3 Structured IR | Implemented subset | Shape-checked vector registers, fixed/active scalar coefficients, dense/diagonal/CSR/low-rank/Kronecker, elementwise and reductions. General tensor/control/solver semantics pending |
| 4 Lowering contract | Partial formal coverage | `StructuredWire`: exact certified fixed-operator lowering, forward/transpose, emission accounting; exported fixture checked by Rust. Full grammar/parser roundtrip and nonlinear native correspondence open |
| 5 Dense and elementwise | Implemented | Native matrix actions, add/mul, five unary primitives, sum, copy; exact/float differential fixtures |
| 6 Diagonal and sparse | Implemented | Explicit diagonal/CSR, bounded automatic exact-pattern detection. CSC/triangular/block/band pending |
| 7 Low rank and Kronecker | Implemented | Explicit active factors, factorized axis actions, bounded fixed integer search. General exact/approximate recognition open |
| 8 Structured AD | Implemented, partial proof | Forward JVP and seeded reverse-over-duals with parameter/input/seed directions. Exact axis adjoint and derivative theorems; native machine refinement, independent reverse-only path and checkpointing open |
| 9 Recognition and preparation | Implemented subset | Opt-in staged fixed pattern selection and mixed fixed/active residual split, exact integer reconstruction and dense fallback. Not all Lean recognizers integrated; no approximate rank or certified floating rewrite |
| 10 Accuracy and performance | Initial measured baseline | Exact-rational reference, Lean export, V2/model-family comparisons, six diagnostic native benchmarks. Real Stan imports, end-to-end sampler comparisons, measured memory and wider hardware coverage open |

Do not change `Ordered` to an algebraically reassociating default without a numerical policy review. The previous 136 Mathlib research cases remain registered. Full combined CI is required on merge; individual new cases are audited from clean dependency builds. See `VERIFICATION.md` for precise scope.


## Round 12 batch

Baseline: round 11, commit `9a2776855918f867f4725de0c1c5a288ef367db2`.

| Priority | Status | Evidence / remaining work |
|---|---|---|
| 1 Portable lowering and parser correctness | Partial formal coverage | `StructuredBytecode`, `CoefficientBytecode`, `PackedRowsWire` prove checked token decoding, exact fixed-plan flattening, packed addresses and actions. Raw ASCII lexing, all active/nonlinear lowering, numeric conversion, and Rust refinement remain open. |
| 2 Block/band/triangle/batch | Implemented subset | Explicit compact contiguous rows, shared matrix across batch/lane axes, bounded automatic row-run recognition. These are matrix actions, not triangular solves or arbitrary tensor contractions. |
| 3 Reusable workspaces | Implemented | Borrowed result API, warm zero allocator calls in the benchmark. Owned result and initial preparation still allocate. |
| 4 Structured memory scheduling | Implemented, partial proof | Forward liveness and block-frontier checkpoint replay, guard preserving; generic replay theorem and native bitwise regressions. Coefficient tape and adjoints remain separate, checkpoint metadata allocates. Optimal checkpoint schedules and machine memory refinement open. |
| 5 Scalar/structured selection | Implemented subset | Explicit adaptive calibration among ordered vector, reassociated vector and eligible V2 scalar candidates. Median warm time and amortized preparation; rejects mismatching sample. V3 scalar expansion and all-input guarantees open. |
| 6 SIMD and hardware costs | Implemented subset | AVX2 forward independent-lane axpy, feature detection and scalar fallback; measured on one host. Reverse SIMD, other architectures, threading and BLAS open. |
| 7 Numerical certificates | Conditional pointwise checker | Independent bounded V2/V3 reference enclosure, all six vectors checked against actual Rust output, fallback or rejection. Interval gate theorem, Decimal endpoint assumption, not universal IEEE or verified native implementation. |
| 8 Stan MIR | Experimental subset | stanc3 v2.40.0 lowered MIR parser; four models without source hash selection. Fixed data, scalar/vector/real-array values, fixed matrices, lower-bound transforms, direct normal/Cauchy likelihoods. Unsupported constructs rejected. Full overloads, constraints, loops/functions and Stan runtime comparison open. |

Five new cases (34 audited statements); previous 138 case sources unchanged.
Combined Mathlib suite: 143 registered cases and 528 listed theorems. New cases
passed locally; combined CI must still run. The Rust runtime is experimental;
`Ordered` remains the default. No user-facing API stability promise.

## Round 13 batch

Baseline: round 12 (`c85e87365de8b3776dac301f0485b74f384eed8b`).

| Priority | Status / remaining obligation |
|---|---|
| Portable parser/native refinement | Checked indices, scatter semantics, 1,500 parser mutations; complete ASCII grammar, numeric decoding and Rust refinement still open. |
| Tensor primitives/solves | Gather, scatter-add, broadcast and packed upper/lower triangular solve; exact lower substitution and adjoint contracts, generated differential checks. General tensor contractions and numerical factorization remain open. |
| Native execution | Reverse lane AVX2, checkpoint and workspace compatibility. Fusion, reverse-only execution, coefficient/adjoint checkpointing, threading still open. |
| Adaptive planner | Bounded V3-to-scalar expansion for eligible ordered programs, up to 16 calibration samples. No global mixed-subgraph decomposition or universal numeric certificate. |
| Numerics | Stable sigmoid/softplus, exact-rational componentwise triangular residual certificate. Not verified IEEE/transcendental semantics or a production error estimator. |
| Stan MIR | Static integer loops, scalar indexing, upper and two-sided bounds, logistic/lognormal densities. Two new stanc3 fixtures; functions, dynamic control flow, rich constraints, multidimensional arrays and full overloads open. |
| Stan comparison | Optional BridgeStan correctness-first comparison harness; not executed against Stan locally (dependency unavailable). |
| Python/samplers | Versioned C ABI and ctypes prepared executor, serialized same-handle calls, scalar target gradient/HVP methods. Wheel packaging, gradient-only fast path and sampler integration benchmarks open. |

Four new cases / 25 theorem statements; combined suite 147 cases / 553
statements. All four new cases passed strict audit; the previous 143 case
sources are unchanged. The combined suite awaits independent CI. Native
regression: 26 Rust tests, 23 Python tests (including built shared library),
795 comparisons across the four native differential scripts, of which 582
use exact rational references. No new Cargo dependency. All results are
research API results, not a production or end-to-end formal guarantee.

## Round 14: target semantics and execution overhead

- MIR target modes: `full` (new default), `proportional` (Stan 2.40
  sampling-statement masks), `prepared-full` (fixed-expression staging and
  scalar-scale hoisting), `legacy` (historical offset target). The supported
  normalized density subset is normal, Cauchy, logistic and lognormal. All
  comparisons assume finite valid values, positive finite scales, and the
  MIR target's synthetic input `[1.]`. Prepared-full is an explicit numerical
  rewrite, not a bitwise or universally certified policy. It folds eligible
  fixed operations but does not yet eliminate all fixed register traffic.
- Native parameter-gradient path: reusable scalar f64 tapes, cached unary
  slopes, conservative static parameter activity, no input cotangents or
  mixed-mode output. The old full six-output API is unchanged. The C ABI gains
  optional `axd_gradient` and diagnostic `axd_profile` symbols; ABI 1 callers
  remain compatible. The gradient-only path may succeed on a wider finite
  domain than the HVP path. No new Cargo dependency.
- Actual Stan: seven compiled models including a mixed sampling/explicit
  lpdf fixture, plus regression scaling and O1/Oexperimental runs. Both
  normalized and proportional targets are validated without fitting offsets.
  See BENCHMARKS.md. Remaining substantial large-N overhead is native
  observation-wise primitive execution, not just Python overhead or HVPs.
- Two new proof cases, 15 audited statements; 149 registered cases / 568
  statements total. Exact target masks and dependency pruning contracts are
  mathematical abstractions with stated hypotheses, not Python/Rust frontend
  or machine-level refinement. Full combined CI remains required.

## Round 15: explicit fused normal research kernel

- A zero-allocation Rust value/gradient prototype handles nonempty, finite
  scalar/vector broadcasting with positive scale, explicit target masks and
  independently inactive argument gradients. Common scale uses one reciprocal
  when finite and one accumulated scale score. No change to `Ordered`, the
  portable IR, automatic Stan import or C ABI. It changes floating operation
  order; empty reductions, Stan's complete domain/exception semantics, HVPs,
  native correspondence and numerical admission remain open.
- Four strict Lean axiom-audited exact-real contracts: lane JVP, finite
  reduction JVP, shared scale score, disjoint shard composition. Registry:
  150 cases / 572 statements. Full combined CI remains required.
- Exact-rational reference tests check 1,440 component comparisons against
  independent second-order jets and check shard recombination. NumPy augmented
  QR prototype preserves the residual norm rather than subtracting squared
  norms; not an automatically recognized or certified rewrite. A simple
  measured-cost selector ranks explicitly admitted plans only.
- Local Rust release benchmark compares the same explicit normal target with
  AxiomAD's prepared V3 primitive implementation. It is not a new Stan
  benchmark. See `research/runtime/round15.md` for measurements, scope and
  the proof/performance plan.

## Round 16: proof-first continuation

- 5 new research proof modules and 44 newly audited theorem statements;
  155 registered cases / 616 statements in the combined registry. Prior
  case sources and registrations unchanged; full combined CI still required.
- Exact normal broadcast, seeded reverse/mixed derivative and fused schedule
  contracts; normal-specific fixed-scale offset; conditional residual and
  gradient compression-error certificate; abstract lazy adjoint refinement;
  exact shard ownership and conditional reduction-tree error propagation.
- Core build, tests and axiom audits, research harness tests and unchanged
  native/Python regression tests pass. No new optimization, runtime, parser,
  Stan importer or numerical-policy change. See
  `research/mathlib/round16-proof-gates.md` for precise scope and remaining
  compiler, native and IEEE proof gates before performance development.

## Round 17: consolidated proof-first gates

- Ten new Mathlib research cases, 74 new theorem registrations; combined
  registry 165 cases / 690 statements. Normal-region contextual substitution,
  reverse trace pairing, indexed wire subset, exact rational binary64 and
  special-function checkers, compression HVP and rational admission/cache,
  shared log-link distributions, vector pullbacks and perturbed division.
- The scope and remaining machine/production obligations are recorded in
  `research/mathlib/round17-proof-gates.md`. No change to native execution,
  compiler lowering or numerical policies; the complete previous registry
  is not re-audited in this increment.

## Round 58: stable reductions and numerical admission

- Eight previously missing priority-one labels have bounded native V4
  providers; active gamma/beta CDF parameter jets and log1pmx are added.
  The 167-label reviewed census has 25 missing dedicated labels remaining.
- Twelve additional registered exact-rational admission theorems passed
  local strict builds and kernel audits. Reference versus machine
  correspondence is still an explicit open gate.
- Rust 93 tests, Python runtime 35 tests, checker/harness 58 tests passed.
  See [round 58](research/verification/round58-special-reductions.md) for
  numerical domains, oracle checks, exact-rational decisions, and limitations.

## Round 59: actual Rust V4 admission and arena refinement

- Fourteen shared native helper contracts and 25 consequences/trace theorems
  passed fresh Charon/Aeneas extraction, Lean builds and kernel audits.
  The 39 new registered native theorems are separate from the ordinary and
  optional research registries. No whole-operation refinement level is promoted.
- Both V4 executors use the extracted helpers for the indicated paths. The
  existing chronological arena proof now applies to admitted extracted
  transition traces; binding the complete Rust validator and evaluator to
  these traces is still open.
- 95 Rust tests passed debug and AVX-512 release; strict Clippy passed.
  See [round 59](research/verification/round59-native-v4-refinement.md) for
  exact scope, reproducibility, and outstanding validation.

### Round 60A: native proof integrity

The 48 Round 59 native registrations and 20 directly extracted helpers have a
full fresh 10-module baseline audit (587 local declarations, no unexpected
axioms), including the binary64 decoder bridge. Contract and Rust scope locks,
a registry, proof dependency reports, CI and mutation checks are added. See
`research/verification/round60-proof-integrity.md`. This is not a promotion of
any full operation group to L4. Repository branch protection and first remote
workflow execution remain owner-side work.

### Round 60B: allocation, activity and dense adjoint contracts

Five new directly extracted Rust helpers and fourteen consequences/compositions
passed a fresh full 11-module audit with the integrity gate enabled. There are
now 25 directly refined helpers and 67 registered native theorems (675 local
declarations audited, zero unexpected axioms). All previous contracts were
preserved. Rust debug 97 tests and strict Clippy passed. See
`research/verification/round60-native-allocation.md` for exact scope and the
remaining-work backlog. Full allocator/validator loops and floating-point
execution remain open.

### Round 61: complete native bulk admission and table binding

Four additional actual Rust functions, including three entire loops and their
combined entry point, now have exact Lean contracts. The bulk planner builds
its actual execution slot table from the admitted allocation certificate.
101 native contracts (34 new), 29 algorithm bindings, 14 fresh audited
modules and 939 local declarations; all 67 earlier contracts preserved.
Rust debug 100/100, strict Clippy passed. No whole-operation L4 promotion.
Full allocator heap/free-list, input lifetime correspondence, scalar validator,
graph scheduling and numerical execution proofs remain open. See
`research/verification/round61-native-arena-validation.md`.

### Round 62: exact required-lifetime admission

The bulk planner now retains its original register-indexed lifetime requirements
and checks the allocation certificate against them in both directions. The
actual combined Rust admission function checks logical correspondence before
physical admission and slot binding. A successful result preserves every
requested register, width and inclusive lifetime; no missing, duplicate or
extra entry can be hidden by a forged inverse map. The returned required slots
are in bounds and disjoint whenever their required lifetimes overlap.
118 native registrations (17 new), 35 directly bound Rust functions, 16
freshly audited modules and 1,070 local declarations; all 101 prior contract
fingerprints preserved, zero unexpected axioms. The graph-to-requirement
analysis, allocator generation and executor callers remain open. No whole-group
L4 promotion. See `research/verification/round62-native-required-layout.md`.

### Round 63: native graph activity and forward lifetime scheduling

The extracted bulk activity and forward lifetime loops now have exact contracts
on normalized graph descriptors; the shared read-event retention loop has an
exact maximum-event and batched-composition contract. Earliest adjoint arrival,
input-adjoint export and requirement-table construction are directly refined.
Seven new proof modules register 63 additional statements and 14 Rust functions,
bringing the native registry to 181 statements and 49 bindings. The schedule
bridge connects supplied logical reads to admitted physical slots. Rust debug
106/106 and strict all-features Clippy passed. Full public graph projection,
reverse traversal/read selection, initialization and actual execution remain
open; see `research/verification/round63-native-schedule.md` and the validation
archive for proof-audit evidence and limits. No whole-operation L4 promotion.

### Round 64: native reverse arrivals and adjoint endpoints

The bulk planner now calls the extracted descending reverse traversal and
adjoint endpoint scan. Exact candidate-minimum and reachability contracts,
normalized reverse primal-read policies, and a bridge to admitted disjoint
runtime adjoint slots are proved. Four new proof modules add 38 public
statements and seven Rust bindings: 219 native registrations, 56 bindings,
27 audited modules, 1,737 local declarations, zero unexpected axioms.
All 181 prior specification fingerprints and 49 algorithm bindings are
preserved. Rust debug 108/108 and strict all-features Clippy passed.
Full public graph projection, reverse primal-read retention caller,
adjoint initialization and actual numerical accumulation remain open.
See `research/verification/round64-native-reverse.md`. No whole-group L4
promotion, and preparation overhead is not benchmarked.

### Round 65: native reverse lifetimes and execution initialization

The actual bulk planner uses the extracted complete reverse lifetime scan and
projects the admitted chronological adjoint entries directly to initialization
events. The evaluator calls the extracted span fill, due-initialization and
scalar seed routines, and uses the refined relative source index calculation.
Four new modules add 41 statements and nine bindings: 260 native registrations,
65 bindings, 31 fresh audited modules, 2,033 local declarations, no unexpected
axioms. All 219 previous fingerprints and 56 algorithm bindings are preserved.
No whole-group L4 promotion. Full public descriptor projection, score arena,
actual executor ordering/accesses, numeric accumulation and machine arithmetic
remain open. No performance benchmark. See
`research/verification/round65-native-execution-schedule.md`.

### Round 66: ordered adjoint accumulation and gradient export

The actual bulk sum pullback and weighted score/axpy updates now use extracted
ordered accumulation loops. The evaluator's gradient export calls the verified
checked export routine, including disconnected active inputs and exact output
coverage. Four new proof modules register 29 public statements and five Rust
bindings: 289 native registrations, 70 bindings, 35 fresh audited modules,
2,260 local declarations, no unexpected axioms. All 260 previous fingerprints
and 65 bindings are preserved. Rust debug 113/113 and strict all-features
Clippy passed. Primitive arithmetic and zero correspondence, full caller/access
ordering and public input descriptor projection remain open. No whole-group
L4 promotion or performance benchmark. See
`research/verification/round66-native-accumulation-export.md`.

### Round 67: scalar arithmetic refinement

All nine scalar groups now have shaped binary64 value/gradient/HVP paths.
Three new modules add 21 native statements and 12 Rust bindings: 310 native
registrations, 82 bindings, 38 audited modules, 2,428 local declarations and
zero unexpected axioms. All 289 previous fingerprints and 70 bindings are
preserved. The actual scalar/jet kernels have explicit ordered formula
contracts, and the extracted u64 sign transformation has an exact binary64
decoder proof. Rust regression 115/115 and strict Clippy passed. Concrete
f64 arithmetic translation is blocked by the tested pinned Aeneas backend;
primitive instance, numerical error and complete executor correspondence
remain open. No whole-operation L4 promotion. See
`research/verification/round67-native-scalar-arithmetic.md`.

### Round 68: concrete binary64 rounding certificates

All nine finite scalar primitives have an opt-in checked candidate API.
Six new modules add 54 registrations and 15 Rust bindings: 364 native
registrations, 97 bindings, 44 audited modules, 2,780 local declarations,
zero unexpected axioms; all 310 earlier fingerprints and 82 bindings preserved.
Universal acceptance soundness includes nearest-even rounding, sign and domain
checks. Rust 117/117, strict Clippy and 154,818 independent rational challenges
passed with no false acceptances. Add/sub/FMA may conservatively reject large
exponent alignments; the ordinary V4 primitive instances and integrated
value/gradient/HVP error bounds remain open. No whole-operation L4 promotion.
See `research/verification/round68-binary64-certificates.md`.

### Round 69: certificate-backed scalar workspace

The opt-in shaped `Plan::checked_workspace()` evaluates the arithmetic-only
plan through a certificate-backed word carrier, with checked value, gradient
and HVP arithmetic, no unchecked numerical fallback, and explicit rejection.
Extracted trait and local-jet contracts compose with the concrete raw-word
nearest-even certificate. Rust 119/119 and strict Clippy passed. Complete
caller/executor and exact-real error propagation remain open; no L4 promotion.
See `research/verification/round69-certified-scalar-workspace.md`.
Fresh full audit: 379 native contracts, 103 Rust bindings, 47 modules,
2,933 local declarations and zero unexpected axioms; all 364 earlier
fingerprints and 97 earlier bindings preserved.

### Round 70: complete scoped L3 reference coverage

All 39 registered maturity groups now have level-3 scoped reference evidence
(previously 27). Three arithmetic groups reuse hash-matched Round 69
certificate evidence; seven densities and two optimization groups have new
executable exact-rational references. The fresh three-case dependency audit
passed 13/13 cases, 135 registered statements, 679 local declarations and zero
unexpected axioms. Twenty-five new ordinary theorem registrations bring the
combined count to 2808. All 379 native registrations and 103 bindings remain
unchanged; no complete L4 promotion. The 39-group milestone is enforced by
CI consistency tests, not a claim about all 169 implementation-census labels.
See `research/verification/round70-complete-l3-reference.md`.

### Round 71: signed raw arithmetic trace refinement

The public raw-word trace checker validates all input words, prior register
references and arithmetic result certificates. The signed real error bound
and graph-wide error-radius recurrence are proved for all nine arithmetic
opcodes, conditional on the recurrence and its domain margins. Actual AD
trace correspondence and executable radius computation remain open; no
whole-group L4 promotion. Rust 121/121 and strict Clippy passed. Fresh full
native audit: 399 contracts, 107 Rust bindings, 51 modules, 3,211 local
declarations and zero unexpected axioms. All 379 earlier fingerprints and
103 earlier algorithm bindings preserved. See
`research/verification/round71-signed-arithmetic-trace.md`.

### Round 72: executable radii and fixed-program trace binding

The new extracted Rust checker binds every candidate input and reported
result to the independently fixed arithmetic program. The exact-rational
Lean checker now computes and validates the whole radius table, proving
error bounds against the independent program semantics on acceptance.
Classical local value, gradient and Hessian contracts cover all nine scalar
opcodes. This is not yet a proof of shaped V4 AD program generation or
output-register selection; all 39 groups remain at L3. Fresh native audit:
420 contracts, 110 Rust bindings, 54 modules, 3,382 local declarations, no
unexpected axioms; all 399 previous contracts and 107 bindings preserved.
Rust 122/122, strict Clippy and the executable five-case budget fixture
with 12 exact independent radius comparisons passed. See
`research/verification/round72-executable-budget-trace-binding.md`.

### Rounds 74--77: shared reference and observed native shaped budgets

A proven direct shared-register forward/reverse compiler replaces tree
expansion in the reference checker. Independently specified shaped
arithmetic, constants, sums, scaling and local arithmetic are linked to
scalar exact-real value/gradient/HVP semantics. The executable Lean batch
checker composes the reference radius and observed binary64 distance.
All 36 genuine shaped native test results passed both allocation policies;
10 mutations were rejected, and 168 exact observed-output bounds were
independently checked. Incremental audit: 550 contracts, 110 bindings,
64 modules (7 fresh; 57 baseline source-hash matched), 4,334 declarations,
zero unexpected axioms. The Rust production API is not yet integrated with
this gate, and universal native schedule/caller correspondence is open.
Strict maturity remains L3 39/39, L4 0/39. See
`research/verification/round74-77-shared-shaped-output-budget.md`.

### Rounds 78--81: certified public arithmetic result API

The opt-in `CertifiedPlan` and `CertifiedWorkspace` preserve and certify the
public shaped request and captured native output words. The mandatory gate
and exact returned-word binding of the extracted Rust release core are
proved under explicit authentic-receipt premises. Canonical request and
error-radius semantics are checked independently. The trusted deployment,
Rust typed descriptor/serialization/bitcast boundary, and complete outer
caller refinement remain open; the legacy API is unchanged. Strict group
maturity remains L3 39/39, L4 0/39. See
`research/verification/round78-81-certified-workspace.md`.
Fresh incremental audit: 567 contracts, 112 Rust bindings, 67 modules,
4,646 declarations and zero unexpected axioms. Rust 124/124 and strict
Clippy passed; the test-only shared Lean relay certified all 42 valid
fixtures, rejected 13 invalid/failure cases, and checked 182 independent
exact-rational output bounds.


### Round 108: exact ordered sum local AD

The new direct `exact_sum` raw-word API adds an arbitrary-length ordered
reduction, exact JVP and coordinate gradient/HVP getters. The extracted
loop terminates and refines a total functional prefix policy, and the
independent real finite sum and its derivatives agree on acceptance.
The 17 target theorems compiled, and the focused kernel audit checked
all new targets without unexpected axioms or extra public premises;
all 96 existing exact arithmetic fingerprints were preserved. Rust
150/150 and strict Clippy passed. One new scoped L4 path; the whole-group
milestone remains L3 39/39, L4 0/39. The combined clean CI audit remains
required. See `research/verification/exact-sum/README.md`.

### Round 109: exact ordered dot product AD

The new direct `exact_dot` API evaluates two independently active vectors
and their direction vectors in an allocation-free, ordered exact fold.
The extracted Rust loop has total functional admission/rejection, finite
inputs and exact primal/JVP on acceptance; all in-bounds local coordinate
queries are then admitted with correct classical gradient and HVP. The
separate coordinate API checks bounds and its own local product policy.
All 22 target theorems (6 calculus, 16 native) compiled and passed the
strict kernel/dependency audit without unexpected axioms or extra public
premises. Fresh extraction preserved 250 earlier blocks and added 7;
all 113 previous exact arithmetic/sum fingerprints matched. Rust 153/153
and strict Clippy passed. One new scoped L4 path in `linear`; whole-group
maturity remains L3 39/39, L4 0/39. The focused audit reused the locked
Round 108 dependency build; the complete clean CI workflow was not rerun.
See `research/verification/exact-dot/README.md`.

### Rounds 108--109: clean focused verification closure

Round 110 development reproduced the pinned exact-arithmetic dependency
build from source and fresh Rust extraction. All 96 original arithmetic,
17 sum and 22 dot theorem fingerprints and their associated source locks
matched. Both complete sum and dot audit entry points passed on the clean
build. The scoped L4 paths are retained unchanged; this is not a promotion
of the entire `sum` or `linear` group. The unrelated rounded/sqrt/FMA and
whole-repository CI workflows were not completed in this focused run.

### Round 110: exact matrix-vector row and JVP

The new direct `exact_matvec::exact_matvec_row` API validates the full
rectangular shape and row index before reading a row of a row-major active
matrix and a shared active vector. Checked shape multiplication and both
machine-index additions refine unbounded mathematical indexing. The
extracted loop terminates and implements the unique ordered exact policy;
its two admitted words decode to the independent real matrix-vector row
and classical JVP. The top-level `row_complete` theorem has no external
shape, domain or finiteness premises. Other rows can independently reject.
All 15 targets (2 calculus, 13 native) passed the strict kernel/dependency
checks; fresh extraction preserved 257 earlier declarations and added 7.
All 135 preceding exact arithmetic/sum/dot theorem fingerprints matched.
The new audit entry point also reproduced its 15-target lock on the clean
arithmetic/sum/dot dependency build.
Rust 156/156, strict Clippy and 38 Python integrity tests passed, including
768 independent dyadic matrix row/JVP checks. The new scoped L4 path
covers one output coordinate at a time; it does not cover atomic vector
materialization, transpose action, shared-vector VJP or HVP, rounded
arithmetic, or V3/V4 integration. Whole-group maturity stays L3 39/39,
L4 0/39. See `research/verification/exact-matvec/README.md`.

### Rounds 111–112: exact matrix-vector transpose action, VJP and HVP

The new `exact_matvec_pullback` direct raw-word API evaluates a coordinate
of `A^T v` or `v x^T` and its fixed-cotangent directional derivative in
one allocation-free kernel. The strided column traversal has checked
rectangular extent, machine multiplication/addition and slice bounds,
strict loop termination and complete local admission/rejection. The
independent real scalar objective `v^T A x` proves the coordinate VJP and
adjoint identity. Round 112 differentiates its actual classical partial
functions (`deriv`) and proves that the second result word equals the
HVP coordinate `dA^T v` or `v dx^T`; Hessian symmetry also follows. The
four public native refinement theorems have no external premises. The
local policy requires exact primal and directional prefixes; unread
coordinates, caller shape association, atomic whole-matrix/vector
admission, nonlinear downstream seed directions, rounded arithmetic and
V3/V4/FFI/SIMD lowering remain outside these scopes.

Fresh extraction preserved 264 earlier declaration blocks and added 6.
All 24 VJP and 9 HVP targets passed the strict kernel/dependency audit
with no unexpected axioms, unsafe or partial declarations. The 150
previous exact arithmetic/sum/dot/matvec fingerprints were checked using
the Round 110 clean compiled inventory, and both new locks reproduced
from the new audited inventory. Rust 160/160, strict Clippy and 39 Python
integrity tests passed, including 256 independent dyadic matrix cases
(4,063 coordinate comparisons, gradient-difference checks and 256
forward/reverse adjoint identities). The new modules were freshly
compiled against the previous clean dependency build; full clean CI was
not rerun. Two new scoped L4 contracts over the same native kernel;
whole-group maturity remains L3 39/39, L4 0/39. See
`research/verification/exact-matvec-pullback/README.md` and
`research/verification/exact-matvec-hvp/README.md`.

### Rounds 113–115: atomic matrix-vector AD and nonlinear pullback building blocks

Round 113 materializes all fixed-seed matrix-vector value/JVP and input
VJP/HVP pairs atomically, in forward-row, vector, then row-major matrix
order. `array_complete` proves complete unique admission/rejection and
all numerical and classical calculus coordinate postconditions. The
1,048,576-pair cap bounds logical output only; allocation failure is
outside the model. Round 114 verifies the composition of two selected
rows of one shared active matrix-vector product by add/sub/mul, including
repeated row indices. `graph_complete` proves exact value and classical
JVP, not a general graph traversal. Round 115 adds exact directional
pullbacks with active cotangent `(v,dv)`, namely `(A^T v, dA^T v+A^T dv)`
and `(v x^T, dv x^T+v dx^T)` per coordinate. Independent classical calculus
covers differentiable seed curves. Seed provenance and an end-to-end
nonlinear objective HVP, whole-array active-seed materialization, general
SSA, rounded arithmetic and V3/V4 lowering remain open.

Fresh extraction preserved all 270 earlier declaration blocks and added
12 (5/1/6). The 10/7/25 new target theorems passed strict kernel and
closure checks with no unexpected axioms, unsafe/partial declarations or
extra public premises. The 183 previous locks were verified against the
previous audited dependency inventory and source hashes; all 42 new
locks reproduced against the new inventory and final extraction. Rust
164 tests, strict Clippy and 38 selected Python integrity tests passed.
The Rust composition tests cover 256 independent dyadic cases and
nonlinear seed/seed-direction propagation, invalid shape/index/opcode,
late atomic failure and output-cap rejection. Three new scoped L4 paths;
39/39 reference L3 and 0/39 whole-group L4. Fresh compilation of the new
modules reused the previously audited dependencies; full clean CI was
not rerun. See `research/verification/exact-matvec-{all,graph,dynamic}/README.md`.

## Rounds 116-120: exact SSA and active-cotangent arrays

Baseline: round 115 (`5309e38`). Round 116 adds the bounded atomic
active-cotangent array path, with 10 locked targets and complete native
admission and classical coordinate postconditions. Round 117 adds the
bounded chronological scalar SSA forward trace (add/sub/mul, all-active
leaves, shared indices), with 17 locked targets for unique admission,
termination, index bounds and independent classical value/JVP at every
position. Both are scoped L4, not whole-group promotions.

Rounds 118-120 implement the ordered descending reverse sweep, nonlinear
cotangent/directional-cotangent generation, and integrated exact scalar
objective over active A*x rows. They remain experimental native paths:
strict Lean correspondence of the shared reverse traversal and classical
adjoint/HVP, seed provenance and wrapper composition is not complete.
No unfinished proof is added to the audited build. Fresh extraction
preserved all 282 prior declaration blocks and added 33 (5/18/10).
All 168 Rust tests and strict Clippy passed, including 1,024 random
scalar SSA and 256 nonlinear matrix-vector differential cases using an
independent integer forward reference. The two new locks were established
with freshly compiled modules and the previously audited dependencies;
full clean repository CI was not run. The exact ordered policy rejects
inexact prefixes, even if a different arithmetic order would admit them.
The resource caps bound logical output/tape positions; allocation failure
is outside the model. General rounded execution and V3/V4 correspondence
remain open. See `research/verification/exact-{matvec-active-all,ssa,matvec-ssa}/README.md`.


## Rounds 121–125: reverse SSA proof continuation

Baseline: `8251972`. This batch deliberately closes earlier 118–120
proof obligations before starting rounded arithmetic. Round 121 locks
18 targets for the actual shared reverse traversal and unique ordered
admission/rejection. Round 122 locks 11 targets for independent real
adjoint curves and their line derivatives. Round 123 locks 8 targets
for the global shrinking-prefix transpose identity, including repeated
operand edges. Round 125 locks 13 targets for the matrix SSA wrapper's
row construction, downstream seed extraction, export and complete
composition of its native admission policies. Round 124 locks 13 targets for the independent classical coordinate
gradient/HVP bridge and `classical_complete`. The composed matrix-objective
chain rule remains open.
At the end of Round 125 the wrapper proof did not yet establish the full
classical matrix-objective HVP (closed in Rounds 126–127 below). Round 124
adds one scoped L4 public scalar SSA path; the other four locks
are supporting proof obligations. No whole-group promotion is assigned. The Rust algorithms are
unchanged. All 168 Rust tests, strict Clippy and fresh extraction
comparison of all 315 reviewed declaration blocks passed. The new
modules were freshly compiled/audited using the previously audited
dependency build; full clean CI was not rerun.


## Rounds 126–130: classical matrix SSA and extended arithmetic

Baseline: `2fdf59b`. Rounds 126–127 complete the independent classical
matrix-objective chain rule and `classical_complete` refinement. All 16
new target theorems passed the strict kernel audit; both the wrapper and
classical scalar SSA dependency branches are source/fingerprint locked.
The API `exact_matvec_ssa_ad` now has scoped L4 for its exact ordered
admission and value/JVP/gradient/HVP output, including nonlinear matrix
input paths. There is no whole-group promotion.

Rounds 128–130 add a separate experimental `exact_ssa_extended_ad`
public API. Its unary, binary and ternary local jets reuse exact negation,
square, reciprocal, division, FMA, sqrt and add/sub/mul primitives. Local
coefficients and their directional derivatives are stored, and one shared
ordered reverse sweep accumulates all edges, including repeated indices.
The extended graph path is not a full native AD refinement yet. Fresh
extraction preserves 337 earlier declaration blocks and adds 40 (9 nested
negation and 31 extended SSA). The reviewed generated Lean module compiles and passes its strict audit.
Eight additional target theorems lock the independent ordered edge
policy, including bounds, unique acceptance/rejection and preservation
of vector length for a single edge. The public extended graph-level
contract is still open; this is a supporting proof, not another L4 path.
All 171 Rust tests and strict Clippy passed, including 512 independent
mixed-operator forward-reference cases. Exact admission is conservative;
only finite exact intermediates in the prescribed order are accepted.
The cap bounds logical tape positions, not total allocation overhead or
runtime. General rounded execution, extended classical graph proofs,
V3/V4 correspondence and full clean CI remain open. See
`research/verification/exact-{matvec-ssa-classical,ssa-extended}/README.md`.

## Rounds 131-133: complete extended native admission

Baseline: `fa8fe8a`. The extracted nine-operator dispatcher, forward input
and instruction loops, output seed initialization and descending reverse
loop now match independent ordered word-level policies. The public
`admission_complete` contract proves total unique admission/rejection and
correct result tape dimensions, without caller hypotheses. All 31 new
targets passed the strict kernel audit; both public completion contracts
have no additional premises. The existing rounded and exact sqrt/FMA
locks and extended edge lock reproduce. Fresh extraction matches all
377 reviewed blocks. No Rust algorithms changed, and the 171 Rust tests
and strict Clippy pass. The new CI flag is `--ssa-extended-native`.
Classical correspondence of local jets and arbitrary graph derivatives
remains open; no new L4 scope is assigned. Full clean CI was not run.
See `research/verification/exact-ssa-extended-native/README.md`.

## Round 134: generalized arithmetic calculus

The independent real semantics, local chain rule for all nine operators,
differentiability of the coefficients, and arbitrary-edge chronological
transpose pairing pass the strict kernel audit (eight targets). The new
calculus lock binds the previous transpose and native admission locks.
The CI flag is `--ssa-extended-calculus`. Round 135 remains open: the
local word-to-curve relation and its composition into the public classical
gradient/HVP result must be completed. No new scoped L4 path is claimed.

## Round 135: complete classical extended scalar SSA

The 42 new theorem targets establish the local native jet-to-curve
relation, its composition across forward/reverse loops, mathematical
primitive domains on a real neighbourhood, and classical gradient/HVP
refinement of `exact_ssa_extended_ad`. The public `classical_complete`
theorem passed the strict kernel audit without extra premises. No Rust
algorithm changed; fresh extraction matches all 377 reviewed declarations.
The new lock binds 95 source/dependency paths. The `typed-ssa` registry
now includes a complete scoped nine-operator L4 path (23 scoped paths
overall, zero complete whole-group L4). See
`research/verification/exact-ssa-extended-classical/README.md`.

Validation used the previously audited dependency build, fresh new-module
compilation, fresh extraction and the Rust regression suite. Full clean
CI was not rerun. Two pre-existing V4 lock discrepancies in `lib.rs`
were traced to ten added exact-AD module exports; the old locks were
not refreshed without a fresh corresponding V4 proof audit.

## Rounds 136–140: rounded SSA and extended matrix composition

The previous exact scalar SSA L4 contract remains unchanged. Round 136
reproduces all 18 V4 arithmetic and 40 negation-graph theorem fingerprints
(and 25 wide arithmetic prerequisites); only the two reviewed V4 source
locks are reconciled. Round 137 adds a nine-operation exact matrix wrapper,
checked native call-chain policy and conditional classical chain rule,
with 16 locked targets. Rounds 138–140 add a separate experimental
rounded forward/reverse engine, fresh native extraction, numerical regression
oracle and independent interval calculus (17 locked targets). Complete native interval refinement
and graph-wide classical error bounds remain open. No new scoped or whole-group
L4 path is registered. See the `exact-matvec-ssa-extended` and `rounded-ssa`
verification directories for exact boundaries and CI audit arguments.

## Round 142 progress: native rounded endpoint foundation

A small independently checked Aeneas projection establishes finite binary64
word ordering, min/max selection and complete raw-word predecessor/successor
admission and adjacency. All 22 new targets have a kernel-audited contract lock.
The projection is regenerated from the complete native extraction and keeps
all 461 prior declaration blocks unchanged. This establishes discrete rank
semantics, not yet numerical endpoint decoding or interval enclosure. Round
141 and the remaining rounded classical AD milestones (143–150) are still
open. No L4 maturity entries are promoted. See
`research/verification/rounded-ssa-endpoints/README.md`.

## Round 141 progress: extended matrix classical correspondence

The complete classical nine-operator matrix-vector SSA proof and opt-in audit
runner are available in `exact-matvec-ssa-extended-classical`. All 12 named
proof targets passed a diagnostic Lean 4.36.0 kernel audit with unchanged
sources in a combined-module build. The standard module-layout dependency
fingerprint audit and new contract lock remain outstanding. No scoped L4
promotion, default CI change or Rust algorithm change is made in this patch.

## Rounds 142-143: numerical endpoints and exact interval negation

The finite binary64 rank now has an exact rational and real numerical
interpretation agreeing with the independent decoder. Native point/bounds
constructors, numerical zero and positivity guards, and exact interval
negation have complete supporting contracts. The signed nearest-magnitude
bridge derives both outward padding comparisons; the actual rounded arithmetic
calls must still supply its premises. The focused runner reproduces the
22-theorem Round 142 endpoint lock and checks 43 new targets with a separate
module layout. Native add/subtract enclosure and complete rounded graph L4
remain open; the maturity registry and Round 141 lock status are unchanged.
See `research/verification/rounded-ssa-bounds/README.md`.

## Round 144: native rounded interval addition and subtraction

The existing wide nearest-even add/subtract kernels now compose with the exact
finite numerical endpoint interpretation and outward padding. Eleven named
Lean targets establish the numerical bridge and the two native success-
conditional interval enclosure contracts for all real inputs inside their
respective intervals. All previously locked sources and Rust algorithms are
unchanged. The focused combined-layout audit regenerates the same native
extraction, recompiles the supporting modules and checks the new contract lock.
No whole-group or scoped L4 promotion is made: the remaining rounded operations,
local derivative jets, reverse traversal, full graph/error contract and the
Round 141 standard-layout lock are not yet completed. See
`research/verification/rounded-ssa-add-sub/README.md`.

## Round 145: native rounded interval multiplication

Eight named Lean targets prove the exact signed product interpretation, the
finite native multiplication endpoint's two nearest-neighbour comparisons,
the reusable four-corner native min/max hull and its padding, and the complete
success-conditional real multiplication enclosure for both operand signs.
The new audit reproduces the round 144 lock and adds three unchanged native
declarations in a separate projection. No Rust algorithms, earlier contracts
or L4 maturity entries change. Division can reuse the native hull proof; its
endpoint and zero-domain contracts, FMA/square root, local jets and full rounded
AD graph proofs remain open. See `research/verification/rounded-ssa-mul/README.md`.

## Round 146: native rounded interval division and reciprocal

Nine named Lean targets prove signed numerical quotient interpretation, the
finite native division endpoint's nearest-neighbour comparisons, the exact
zero-domain guard, all real quotient corner bounds for both denominator signs,
and the native `constant(ONE)` / `div` reciprocal composition. The audit
reproduces round 145 and adds three unchanged native declarations. No Rust
algorithm or earlier contract changes. This proves zero-containing denominator
rejection and successful-result soundness, not complete nonzero admission or
derivative jet correctness. FMA, square root, local jets and full rounded graph
proofs remain open. No L4 promotion; the Round 141 standard-layout audit is
unchanged. See `research/verification/rounded-ssa-div/README.md`.

## Round 147: native rounded interval FMA and square root

Eleven named Lean targets prove the exact signed fused product-plus-addend
interpretation, the finite native FMA endpoint, its eight-corner hull and
padding, and the complete success-conditional real FMA enclosure. They also
prove numerical square-root rounding, including signed zero at the raw
endpoint, and strict-positive domain rejection and enclosure at the interval
operation. The new audit reproduces round 146 and adds three unchanged native
declarations. No Rust algorithms, earlier contracts or L4 maturity entries
change. Local derivative jets, forward/reverse graph enclosures and the
classical rounded AD error contract remain open, as does the Round 141
standard-layout audit. See `research/verification/rounded-ssa-fma-sqrt/README.md`.

## Round 148: native rounded local SSA derivative jets

Twenty named Lean targets prove the native local dispatcher for all nine
scalar instructions: valid operand indices, conditional finite real value
and JVP enclosures, ordered local gradient and directional-gradient edge
enclosures (including aliases), and the admitted reciprocal/division/sqrt
domains. The reference formulas are algebraically independent of the native
rounded evaluation order. The audit reproduces rounds 144–147, projects
12 unchanged native declarations and locks the local kernel. No Rust
algorithm or earlier contract changes. This is a success-conditional
formula-level result, not a classical AD graph theorem or complete admission
policy. No L4 maturity entries change. Forward/reverse graph enclosures,
classical rounded AD error contracts and the round 141 standard-layout audit
remain open. See `research/verification/rounded-ssa-local/README.md`.

## Round 149: native rounded forward and reverse SSA graph enclosures

Twenty-four named Lean targets prove the native input admission, chronological
forward traversal, final-output adjoint seed, ordered reverse accumulation
and both public rounded SSA APIs. Accepted traces and all adjoint/directional
adjoint pairs enclose the corresponding independent exact real recurrence,
including shared subgraphs, repeated operand occurrences, valid chronological
indices and admitted local domains. The reference prefix is stable, and every
saved real derivative edge points to an earlier position. The graph audit
extends the local-jet lock with 19 unchanged native traversal declarations.
No runtime algorithm or existing proof contract is changed. No L4 maturity
entries are promoted: the classical derivative and quantitative numerical
error contract remains round 150; round 141's standard-layout audit also
remains open. See `research/verification/rounded-ssa-graph/README.md`.

## Round 150: classical rounded SSA derivatives and numerical error radii

Thirty-eight named Lean targets connect the native rounded scalar SSA result
from round 149 to independent classical calculus. All nine opcodes have
local derivative and coefficient-derivative proofs, the forward trace is
classically differentiated, and the reverse sweep is identified with
coordinate partials by the transpose identity and coordinate perturbation.
The derivative of the partial along the affine input line gives the HVP.
The finite returned endpoints provide an exact real, nonnegative absolute
error radius for every certified component. The typed-SSA registry records
a separate success-conditional L4 scope. Complete acceptance/rejection
policy equivalence and whole-group L4 are not claimed. No Rust runtime
algorithm or established proof lock changes. Round 141's exact extended
matrix standard-layout audit is independent. See
`research/verification/rounded-ssa-classical/README.md`.
