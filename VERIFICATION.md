# Verification ledger

## Evidence tiers

1. Mathematical identity (stated assumptions and domain).
2. Executable Lean algorithm with checked equivalence, AD or certificate theorem; strict warnings and allowed foundational axioms audited by `scripts/run_mathlib_research.py`.
3. Exported wire fixture checked against the Lean reference; native differential, regression and malformed-input tests.
4. Formal machine implementation refinement, including parser, indexing, storage, IEEE arithmetic and special-function behavior. This tier remains open for Rust V2/V3.

Never report tier 3 as tier 4. Keep mathematical scope in `research/mathlib/cases.json` and source audits. The exact core is tested separately by `scripts/check.py`. Mathlib CI checks all registered cases by default, with selected case runs available manually; it uses the pinned official cache. Native CI compiles and tests both wire runtimes offline and checks the exported fixture. Diagnostic benchmarks are manually triggered, not flaky pass/fail timing thresholds.

## Round 11 contracts

- `StructuredWire.lean`: row storage/action, transpose, low-rank and Kronecker contractions, flattening, typed fixed-operator lowering, semantic preservation for certified fixed plans, register depth and emission accounting (21 audited theorem statements).
- `StructuredAD.lean`: exact batched axis pairing, dual primal/tangent and shared input/coeff pullbacks, and classical differentiation of these actions along admissible curves (10 audited theorem statements).
- `structured.axd` and `structured-expected.json`: Lean-exported fixed matrix composition, four vectors checked against actual Lean output and Rust execution.
- Native generated tests: parameter sharing, both active factors, repeated reads, seed/input directions, malformed shapes and domains, empty widths, large compact operators, exact detection/fallback, changing fixed data, forward-only path.

## Numerical boundaries

Exact-real algebra and derivative correctness do not guarantee binary64 equivalence. Python V2 fixed staging may use exact rationals; Rust stages in binary64. `Ordered` suppresses automatic restructuring, not all differences from another implementation. `Reassociate` certifies equality of selected integer factors to the prepared coefficient matrix in checked integer arithmetic; it does not certify the evaluation error of those factors. Floating-point counterexample: row of threes, inputs [1e16, 1, -1e16, 0, ...] gives 4 in ordered mode and 0 in factorized mode, versus exact 3. Round 12 introduces an independent diagnostic interval acceptance gate for actual native output. Its exact bound is proved, but the enclosure implementation and Decimal endpoint contract are assumptions, not IEEE or machine-code verification. Robust certified native numerical kernels remain open.

## Gate for new operators

Specify shapes/domains; implement exact semantics; prove forward and adjoint actions and differentiated actions when supported; test export and malformed input; compare native output to independent reference including negative cases; assess rounding and overflow; benchmark equal workloads. Document unsupported forms and reject them, rather than silently approximate. Keep dependency versions and proof source hashes in reports.


## Round 12 contracts (34 newly audited statements)

- `StructuredBytecode.lean` (5): checked register reads and flattening of
  typed fixed-operator plans, retaining all prior registers as a suffix.
- `PackedRowsWire.lean` (9): contiguous row decoding and bounds; exact
  forward/transpose actions; clipped band and block offsets.
- `CoefficientBytecode.lean` (10): canonical integer fields, postfix token
  stack decoding and exact rational evaluation. The token fields are already
  split; no raw string lexer or binary64 conversion theorem is claimed.
- `StructuredReplay.lean` (7): generic checked block execution from a saved
  dependency frontier, preserving results and failures. The Rust liveness
  implementation is tested, not proved to refine this abstract schedule.
- `NativeIntervalGate.lean` (3): endpoint error radius and pointwise acceptance
  for every vector coordinate, assuming the enclosure contains the true result.
- Native regression: 120 new exact-rational comparisons for compact/batch
  operators, 80 MIR native/reference comparisons, AVX2 finite bitwise tests,
  warm allocation measurement, checkpoint replay, guard failures, adaptive
  mismatch rejection, numerical fallback and four model point certificates.

The full Rust parser, raw-text roundtrip, complete active/nonlinear lowering,
index/unsafe SIMD and IEEE refinement remain open. The Stan importer is tested
against independent analytic references and the older model-specific code;
it is not formally verified, and has not been compared against an executing
Stan runtime. It accepts a bounded subset of trusted compiler output only.

## Round 13 scope

- `IndexedOperators`: exact checked-index roundtrip, scatter accumulation,
  gather/transpose pairing, gather composition and broadcast pairing.
- `TriangularSubstitution`: exact recursive lower-triangular solve is a left
  and right inverse under nonzero diagonal hypotheses; uniqueness and quotient
  dual contracts. Rust's upper/lower implementations are differentially tested,
  not machine-refined by this proof.
- `StableBoundedTransform`: complementary sigmoid, its slope derivative,
  softplus derivative and real interval-transform log Jacobian.
- `TriangularResidual`: componentwise residual-error bound using the exact
  triangular recurrence. `solve_certificate.py` is an independent bounded
  rational checker; it does not certify derivatives or floating coefficient
  formation. No small-residual-only acceptance rule.
- New FFI requires valid, correctly sized nonaliasing caller buffers and
  exclusive valid handle ownership. The Python wrapper serializes calls on a
  handle. Catching panics and testing mutations do not prove memory safety or
  complete parser/native correspondence. ABI version is experimental.

Four new proof cases / 25 listed theorems pass; the combined 147-case registry
contains 553 statements. Complete combined CI has not yet been rerun locally.

## Round 14 verification boundary and priorities

`TargetModeContracts` proves exact summand partition, constant retention/drop
and equality of first/second derivatives under all-input independence of the
omitted summands, plus exact broadcast/scale hoisting. `ParameterActivity`
proves inactive-expression independence, zero directional derivatives and
cotangent pairing preservation. The existing `CompilerReverse.mixed_primal`
proof gives scalar projection of the Lean mixed-mode reference. None of these
is a complete refinement of the new Rust gradient path or the Python Stan
mode masks. Native differential tests cover all current matrix storage families
and guards. Stan comparison validates the supported overloads on tested data;
it does not prove all-input Stan semantics, arbitrary constraints, or NaN/Inf
and boundary behavior. In particular Stan can allow infinities or return -inf
where this finite-domain interpreter rejects. Cauchy all-data proportional
calls may skip some Stan checks, whereas this importer intentionally retains
finite positive-scale guards. `prepared-full` assumes the fixed synthetic
input `[1.]` and uses binary64 staging, not exact transcendental folding.

For new optimizations, close the following obligations rather than maximizing
lemma count:

1. Formalize the actual portable grammar and compiler output, including
   coefficient/input dependency analysis, guard preservation, activity and
   the precise first-order and mixed-mode execution semantics.
2. Prove normalized/proportional masks for each Stan overload and notation,
   including transforms, Jacobians, empty values, exceptional domains and
   data-vs-autodiff annotations; compare independently against Stan.
3. Prove executable fused likelihood kernels (value, gradient, JVP, VJP,
   HVP), then prove compiler pattern recognition and substitution into the
   whole graph, preserving guards and fixed/active data boundaries.
4. Prove exact sufficient-statistics and QR residual lowering plus a
   conditioning-aware floating error bound/fallback. Existing algebraic
   identities alone do not justify enabling Gram-matrix reassociation.
5. Establish native refinement for indexing, arithmetic, memory and FFI;
   formalize IEEE 754 basic operations, transcendental error contracts,
   outward rounding and certified numerical solvers. Keep tests and
   benchmarks for non-formal platform/library assumptions.
6. Add broader Stan coverage, frontend-level conformance and sampling tests
   (not a substitute for compiler/runtime proof).

## Round 16: proof-first gates (44 newly audited statements)

- `FusedNormalAD` and `FusedNormalSchedule`: concrete typed broadcast,
  exact lane scores and tangents, scatter-add, seeded VJP/HVP, checked width
  and exact fused reduction/share/scale-mask contracts. These are exact
  reference algorithms, not native or frontend refinement.
- `NormalCompressionCertificate`: exact residual and coefficient-score
  identities, classical coefficient/log-scale JVP and componentwise
  compression-error budgets on a bounded parameter region. The represented
  compressed factors need not be exactly orthogonal or full rank.
- `SeenAdjoint`: exact refinement of lazy reset/first-write/accumulation/
  unseen-skip against dense adjoint updates for a supplied reverse schedule.
- `ReductionTreeError`: complete leaf multiset equivalence, conditional
  addition error and inter-schedule bounds, total shard ownership partition.

The complete numerical and implementation gate, assumptions and next proof
priorities are in `research/mathlib/round16-proof-gates.md`. No runtime or
execution-policy change. All 44 new statements pass strict local axiom
checks; the combined 155-case research run remains outstanding.

## Round 17: consolidated reference verification

Ten new modules (74 theorem registrations) extend the exact reference and
numerical-checking proof chain. In particular, binary64 finite bit-pattern
semantics and independent rational result checks do not assume native
rounding accuracy. Special-function remainder bounds use Mathlib, and the
compression gate checks exact rational error budgets and cache input equality.
Contextual normal fusion, reverse pairing and token-parser roundtrip apply to
the specified reference languages, not every production instruction. See
`research/mathlib/round17-proof-gates.md` for precise assumptions and mandatory
remaining implementation gates. No runtime optimization is activated.

## Round 35: historical audit and sharper interval gate

The strict core audit passed (822 theorem declarations, zero unexpected axioms).
A fresh shared-dependency audit runner checks every local research declaration,
not only registered theorems. The seven new interval-gate theorems and four
rational regression examples pass; the 269-case registry now lists 1,995
theorems. The bounded historical run passed eight cases, timed out on two,
and did not run the remaining 259. No complete historical rebuild or native
refinement is claimed. See `research/mathlib/round35-proof-audit.md` for the
exact results, new runner, mathematical contracts and remaining obligations.

## Round 36: premise inventory and extracted native guards

The research auditor records proposition and instance premises from kernel
binder types. Six native guard specifications and three exact-rational
binary64 decoder bridges are proved against Charon/Aeneas-extracted source.
Ten new Mathlib theorem registrations cover decoder domains and local
rounding contracts. The six guard functions are used by the native runtime;
this is not full Rust evaluator, IEEE arithmetic, or machine-code verification.
See `research/verification/premise-review.md` for the reviewed assumptions,
reproduction instructions, trust boundary and outstanding proof obligations.

## Round 38: numerical and algebraic gates for faster likelihoods

Three new research modules (41 registered theorems and nine rational
regression examples) cover weighted/centered normal likelihood compression
and actual JVP/HVP transfer, an exact rational dot-product trace certificate
for split and fused multiply-add schedules, and local shared-normal numerical
error bounds through the final target and scale score. The registry now
contains 272 cases and 2,046 listed theorems. See
`research/mathlib/round38-proof-gates.md` for the precise assumptions,
validation command, and remaining native/IEEE/trace binding obligations.
No production runtime change or new performance result is claimed.

## Round 39: FloatSpec verification gates

See [the FloatSpec verification notes](research/verification/round39-floatspec.md).
The offline builder can now audit transitive axiom dependencies of every
loaded FloatSpec declaration and report incomplete compilation separately.
A clean partial build and audit passed 11 modules (996 declarations, 561
theorems); no unexpected axioms were found. Six negative/positive harness
regression tests passed. The full IEEE/ErrorBound closure remains incomplete
because of the local build budget. The manually dispatched FloatSpec workflow
provides a pinned clean-build and audit gate, with a reusable cache artifact
on success. No FloatSpec IEEE theorem is admitted into AxiomAD's production
proof chain yet.

## Round 40: FloatSpec CI compatibility

See [the round 40 CI diagnosis](research/verification/round40-floatspec-ci.md).
The first full-production run built and audited 37 of 66 modules, including
1,966 theorems, with no unexpected axioms. The sole direct failure was 30
redundant concrete rounding-mode instance assumptions in `Calc.Round`.
A second vendor patch removes those binders without weakening the linter
or modifying proof bodies. Full verification of the repaired library is
pending a new workflow run. The empty `ErrorBound` scaffold modules do
not provide numerical error-bound proofs.

## Round 41: FloatSpec IEEE and resource repair

See [the round 41 CI diagnosis](research/verification/round41-floatspec-ci.md).
The second all-production run compiled 50 of 67 resolved modules and
passed a kernel audit of 3,173 theorem declarations with zero unexpected
axioms. All seven substantive property modules and the repaired Calc.Round
passed. Three redundant FIX exponent-instance binders in IEEE754.Binary
are removed by a third vendor patch. Pff.Pff hit Lean's 6,000 MiB memory
threshold; the workflow now estimates a runner-specific threshold and uses
one thread for full-library builds. The targeted IEEE scope includes the
full Prop umbrella and does not depend on Pff. All 12 harness tests and
fresh vendor patch checks pass. The new IEEE repair and Pff resource
changes still need confirmation in CI; no native arithmetic proof or full
FloatSpec verification is claimed.

## Round 42: FloatSpec compatibility candidates

[Local build notes](research/verification/round42-floatspec-local.md) record
the remaining Bits and Pff source errors and a candidate proof-script
repair. The prior CI audits passed 5,298 (targeted) and 5,300 (full)
theorems. The new vendor patch is source- and application-checked only;
strict Lean compilation and downstream audit are still required.

## Round 43: remaining normal-decoder and precision repairs

The Round 42 all-production CI report (run 47990896881) built and audited
56 of 67 modules: 11,751 declarations and 8,799 theorems, with no
unexpected axioms. The main Pff module passed with 3,466 theorems.
Two direct failures remained: normal-number validity proofs in Bits and
concrete precision assumptions in Pff2FlocqAux. Round 43 supplies a fifth
vendor compatibility patch. It uses the two remaining boundedness
obligations directly after simplification and constructs local positive
precision witnesses for 24 and 53. The source files match the failing
CI hashes before applying the repair. No linter is disabled. See
`research/verification/round43-floatspec-ci.md` for local resume instructions.
The repair is source- and application-checked, not yet Lean-compiled.

## Round 44: scoped decoder recursion budget

The Round 43 local full-production build reached 63 of 67 modules,
with one failing decoder and three blocked umbrella modules. The user
reported a maximum recursion depth exception in `ofBits_one_val`.
The sixth vendor compatibility patch increases only that theorem's
recursion limit to 8192, leaving its statement, `decide` proof, and
strict axiom policy unchanged. See
`research/verification/round44-floatspec-decoder.md`.
Application checked; strict compilation remains pending.

## Round 45: full FloatSpec audit and numerical contracts

Round 44 has now been confirmed in the user's WSL build and GitHub Actions.
All 67 production modules compiled and 10,002 theorem declarations were
kernel-audited with no unexpected axioms. The transferred WSL cache was
re-audited, and all 14 unsafe declarations are generated constructor-tag
implementations. The updated audit records their names. New independent
integer/discrete and typed-arena reference contracts are registered in the
ordinary research DAG. The optional FloatSpec integration has its own pinned
cache admission gate and fresh contract audit runner. See
[round 45 numerical contracts](research/verification/round45-numeric-contracts.md)
for reproduction and precise limitations. This is not a Rust floating-point
refinement or production arena implementation.

The fresh contract audit passed all four cases, including 57 new named
theorems and the 17 existing binary64-certificate dependencies. It
inspected 353 local declarations and 173 theorem declarations without
unexpected axioms. The binary64 proof-carrying bridge and generic
round-to-nearest error bounds cover four formats; arithmetic bounds are
for the FloatSpec model with explicit hypotheses, not Rust operations.
All 13 auditor and seven cache admission tests passed.

## Round 46: typed reference graph and execution contracts

Six new ordinary research modules add 67 named theorems; the optional
FloatSpec execution bridge adds 19. The typed scalar tape, raw admission,
classical/mixed derivatives, local error certificates, four-format rational
checker, and conservative access lifetimes are specified independently
of the V3 native executor. The optional bridge relates the logical Lean
floating-point models to FloatSpec, and relates the rational checker budget
to the generic model. See [round 46 execution contracts](research/verification/round46-execution-contracts.md)
for the precise proof scope and reproduction commands.

The fresh ordinary audit passed seven cases (82 named theorems including
15 existing arena theorems), auditing 984 local declarations without
unexpected axioms. The standalone Rust probes produced 17,080 exact-word
rows with no mismatch against the independent rational oracle. The Lean
local checker accepted 13,211 finite rows and rejected 1,429 exceptional
rows; 2,440 sqrt rows were independently checked in Python only. These
checks do not prove Rust/LLVM or bind the production V3 schedule to a
reference trace. No native executor changes or new Stan timings are made.

The fresh optional FloatSpec audit also passed all seven cases, including
all 19 new execution-bridge theorems. All audited source hashes match.
The ordinary and optional registries now contain 2,148 and 41 named
research theorems respectively. The core Lean build and 32 Rust tests
passed, as did eight oracle/registry tests, four research-audit tests,
seven Mathlib harness tests and seven external-cache admission tests.
The new Rust example passes rustfmt; the crate-wide format check reports
pre-existing formatting issues in unchanged files.

## Round 47: typed reverse and native scalar V4

See [round 47 V4 contracts](research/verification/round47-v4.md). The
new whole-tape exact reverse derivative and linear chronological arena
admission/write simulation add 20 named theorems. All five cases in the
fresh dependency closure passed, with 671 local declarations and 295
local theorem declarations audited without unexpected axioms. The
ordinary and optional registries now contain 2,168 and 41 named research
theorems respectively. The native layout fixture passes the independent
Lean checker; seven additional Rust integration tests pass in both debug
and release. The V4 scalar prototype has checked discrete types,
contiguous primal arenas and a reusable active-real adjoint workspace.
The matched Stan/V3 benchmark establishes correctness on tested points
and zero warmed Rust allocations, but V4 is slower due to scalarization.
The native schedule and floating-point refinement remain open.

## Round 48: shaped bulk reverse and block arenas

See [round 48](research/verification/round48-v4-bulk.md). The fresh audit
passed three cases (22 new and 15 dependency theorems), 168 declarations
and 85 local theorem declarations, no unexpected axioms. The ordinary
registry contains 2,190 named theorems; with the 41 optional FloatSpec
contracts the combined registry contains 2,231. Exact local vector
pullbacks, fixed-normal gradient/HVP, block writes and initialized
adjoint accumulation are proved. The independent native layout fixture
passes, and all 46 Rust tests pass in debug/release with strict Clippy.
Native bulk schedule correspondence, floating-point refinement, full
historical audit and V4 HVP implementation remain open.

## Round 49: shaped mixed execution and GLM contracts

See [round 49](research/verification/round49-v4-glm.md). The fresh audit
passed three cases (17 new and 19 dependency theorems), 64 local
declarations and 46 local theorem declarations with no unexpected axioms.
The ordinary and optional registries contain 2,207 and 41 named research
theorems respectively. V4 bulk supports directional HVPs and explicit
normal log-scale, Bernoulli-logit and Poisson-log fused kernels. All 49
Rust tests pass in debug/release with strict Clippy. Exact-real stable
branch and seeded mixed pullback contracts are proved; machine libm
error bounds, automatic lowering and universal native schedule refinement
remain open. Full historical proof audit is still pending.

## Round 50: automatic fixed normal and augmented QR

See [round 50](research/verification/round50-v4-optimization.md). The new
23 named mathematical contracts cover augmented Gram identities and
compression-only error bounds for values, scores and HVPs, Givens
rotations, observation count correction and real interval enclosure
requirements. The ordinary and optional registries contain 2230 and 41
named research theorems respectively. The opt-in native optimizer
admits the source before rewriting, rejects shared-intermediate fusion,
checks data compression against independent Gram entry enclosures and
falls back to the original schedule when necessary. Concrete factors are
checked separately using exact rational arithmetic. Full machine rounding,
whole-graph rewrite and native scheduling refinement remain open, as does
the full historical proof audit. No automatic output tolerance or
posterior correctness guarantee is made.

Fresh Round 50 audit: 23/23 registered theorems, 36 local declarations,
29 local theorem declarations, zero unexpected axioms and zero unsafe
declarations. All 55 Rust tests pass in debug and release; strict Clippy
passes. The six QR checker tests, 19 existing proof/registry tests and
35 Python runtime tests pass. Exact independent audit accepted 16
native factors (276 unique augmented Gram entries). All 384 matched
compression points and 768 original-data Stan points passed, as did
the 384 same-factor Stan comparisons. The full historical proof corpus
was not rebuilt. The Portable runtime workflow was updated and its
new commands tested locally, not rerun on GitHub in this round.

## Round 51: signed-margin, lane and folding contracts

See [round 51](research/verification/round51-v4-simd-fold.md). The 18 new
registered mathematical theorems compiled strictly. Targeted kernel audit
passed with 106 local declarations and 57 local theorem declarations; a
separate imported-module audit passed four modules (170 declarations and
103 theorem declarations), no unexpected axioms. The sole unsafe Lean
constant is the generated `Expr.ctorIdx._impl`. The fresh closure audit
stopped after its first successful dependency within the local execution
budget. The targeted proof audit uses the Round 49 dependency artifacts;
full fresh closure and historical rebuild remain pending. The registries
contain 2248 ordinary and 41 optional FloatSpec named theorems (2289 total).
61 Rust tests pass in default debug/release and AVX-512 release; strict
Clippy passed both builds. AVX2 and AVX-512 actual execution was tested on
the available x86-64 CPU. 35 Python runtime tests, 11 proof-harness tests
and 6 QR checker tests passed. Matched Stan comparisons passed. Formal
machine/ISA correspondence, universal native rewrite and libm contracts
remain open; CI still needs its remote rerun.

## Round 52: polynomial Bernoulli and repeated-row aggregation

See [round 52](research/verification/round52-v4-logit-grouping.md). 20 new
named mathematical contracts compile strictly and pass the kernel audit.
The ordinary and optional registries now contain 2268 and 41 named research
theorems (2309 combined). The compiled dependency audit inspected five
modules, 213 declarations, 139 theorems, zero unexpected axioms. Exact-real
truncation and grouping identities are not a machine-level error or native
refinement proof. Reference execution remains default; the SIMD polynomial
and exact-data aggregation are explicit opt-ins. The original, narrower
numeric provider is retained. The complete historical proof corpus was
not rebuilt. Independent high-precision sampled tests passed 4620 points.
See the validation archive for compiler logs, tests and benchmark evidence;
remote CI has not yet been rerun.

## Round 53: blocked SIMD Bernoulli and rounded Horner contracts

See [round 53](research/verification/round53-v4-blocked-logit.md). Both new
modules passed fresh strict source compilation and local kernel audits,
using previously compiled dependency artifacts. Six ordinary and six
optional FloatSpec named theorems; 41 local declarations, 27 local theorem
declarations including generated helpers, zero unexpected axioms and zero
local unsafe Lean declarations. The registries contain 2274 ordinary and
47 optional named theorems (2321 combined). No full fresh dependency or
historical proof rebuild. The Horner contract uses the FloatSpec rounding
model and explicit coefficient/argument balls; native reduction, literal,
overflow and ISA correspondence remain open. No universal logit machine
error guarantee or posterior guarantee is claimed.

67 Rust tests passed default debug/release and AVX-512 release; strict
Clippy passed both configurations. 4620 sampled blocked SIMD Decimal
comparisons, 768 matched benchmark parameter points, packed scalar
bitwise and mixed-mode tests passed; the approximation and reassociated
reduction remain opt-in. The portable workflow has been updated and
syntax-checked, but not rerun remotely. See the validation archive for
actual logs, source hashes and benchmarks.

## Round 54: compact precision and concrete range contracts

See [round 54](research/verification/round54-v4-precision-range.md).
Twelve ordinary and seven optional FloatSpec named theorems passed strict
fresh source compilation and kernel auditing against existing compiled
dependencies: 66 local declarations, 48 local theorem declarations,
zero unexpected axioms or unsafe declarations. Registered totals are
2286 ordinary + 54 optional = 2340. Concrete polynomial words and
rounded range-selection/reduction contracts are now available; universal
native instruction and integer conversion correspondence, full polynomial
error instantiation and finite overflow admission remain open.
Opt-in compact binary32 storage and computation, including scalar HVPs,
and separate blocked binary64 normal/Poisson gradient/HVP kernels are
implemented. 73 Rust tests passed default debug/release and optional
AVX-512 release; strict Clippy passed both configurations. No full fresh
historical/dependency audit or remote CI rerun. Rounding storage and
SIMD reassociation are explicit numerical choices, not exact compiler
refinement or posterior correctness guarantees.

## Round 55: compact blocked kernels and packet budgets

See [round 55](research/verification/round55-v4-compact-precision.md).
Seven ordinary and 15 optional FloatSpec named theorems passed strict fresh
source compilation and kernel auditing against existing compiled dependencies:
107 local declarations, 58 local theorem declarations, zero unexpected axioms.
The single local unsafe declaration is generated Choice.ctorIdx._impl.
Registered totals are 2293 ordinary + 69 optional = 2362. Exact candidate
word selection, nearest-even quotient bounds, dyadic widening, ordered
wide-reduction bounds, and a concrete rounded exponential packet error
contract are available. Native conversion/ISA correspondence, finite range,
full log1p and score error propagation, approximate precision selection and
whole-graph verification remain open. No full fresh historical or optional
closure audit. 79 Rust tests passed default and optional AVX-512 debug/release; strict
Clippy passed both configurations. Independent rational
checker passed 174148 native records; Python runtime tests passed 35/35.
The new compact storage and packed likelihood paths remain explicit opt-ins.
No sampling accuracy or native half arithmetic guarantee. Remote CI has not
yet been rerun.

## Round 56: density sufficient statistics and rounded logit packets

See [round 56](research/verification/round56-v4-density-logit.md).
Fifteen ordinary and eight optional FloatSpec named theorems passed fresh
strict compilation and local kernel axiom audits (78 declarations,
57 theorem declarations including helpers, zero unexpected axioms or
unsafe declarations). Registered totals: 2308 ordinary + 77 optional = 2385.
Exact gamma/beta sufficient statistics and derivative contracts, outward
storage admission, dot-product data-error bounds and rounded log1p/score/
curvature packet bounds are available. Score JVPs retain explicit digamma
first-derivative premises. Native Stirling remainder, machine correspondence,
complete likelihood rounding and posterior correctness are not certified.
Native fixed-observation gamma/beta binary64 kernels are explicit experimental
V4 operations. 85 Rust tests passed default and AVX-512 debug/release;
35 Python runtime tests, 56 verification/checker harness tests and strict
Clippy passed. Independent oracles passed 5488 special-function/density
records and 59015 storage decisions with no false acceptances. No full
historical or fresh optional closure audit, new Stan comparison or remote CI
rerun is claimed.

## Round 57: bounded special functions and implementation inventory

See [round 57](research/verification/round57-special-functions.md).
Seven ordinary named theorems passed strict compilation and local kernel
axiom auditing against existing compiled dependencies (14 local declarations,
zero unexpected axioms or unsafe declarations). Registered totals: 2315
ordinary + 77 optional = 2392. New native binary64 point-density, CDF/tail,
inverse, gamma-family, Gaussian/error-function and bounded Bessel jets are
experimental; reference proofs do not establish native error bounds. The
independent trace oracle passed 6148 admitted rows and reported 114 explicit
rejections, with no error above the scaled 1e-8 fixture tolerance. Inverse
locations use SciPy, other references use 80-digit mpmath. The scoped inventory
covers all 167 registered operation labels, including aliases and partially
implemented domains; 33 labels remain missing dedicated native dispatch and
69 have related building blocks. No new Stan timing, full historical proof
rebuild or remote CI rerun is claimed.

## Round 58: stable reductions and numerical admission

See [round 58](research/verification/round58-special-reductions.md).
Twelve named ordinary theorems passed strict compilation and local kernel
axiom audits; 2327 ordinary + 77 optional = 2404 registered statements.
Native V4 reductions, mixture, bounded Lambert W, 2F1, Owen T and active
CDF parameter jets pass sampled independent numerical comparisons (612
admitted, four expected rejections). Exact-rational reference checkers
admitted 126 records and rejected four negative controls; executable
Python checker/Lean correspondence is not formally established and the
Lean evaluation fixtures exceeded local resource limits. Full native
rounding, historical proof closure and remote CI remain open.

## Round 59: native V4 admission and arena refinement

See [round 59](research/verification/round59-native-v4-refinement.md).
Fresh Charon extraction and Aeneas translation of the actual shared Rust
module, followed by strict Lean builds and kernel auditing of eight modules,
passed all 39 new registered native contracts (14 direct helper contracts,
18 consequences and seven trace/model bridges). There are now 48 named
native-refinement registrations including the nine older guard/decoder
contracts; the ordinary/FloatSpec counts remain 2327 + 77. New module
local declarations: 162, including 121 theorem declarations, zero
unexpected axioms or unsafe declarations. The global trace safety and
logical/physical simulation results are conditional on an admitted native
transition trace and the existing valid-event contract. Whole Rust
validator/allocator/SSA lowering, actual event/value binding, floating-point
arithmetic, FFI and machine-code refinement remain open. No full native
operation maturity promotion, historical rebuild or remote CI is claimed.

### Continuous native refinement integrity (Round 60)

See [the native integrity policy](research/verification/round60-proof-integrity.md).
The complete native audit now checks a reviewed registry, kernel contract
fingerprints and a source-scope snapshot. New registrations require a full
successful rebuild; old contract fingerprints are protected against PR changes.
The required GitHub workflow, mutation challenges and clean-source build
provenance are distinct from the still-open proof of entire runtime callers.

### Round 60B: native allocation and activity

The new `NativeV4Allocation.lean` registers 19 named theorems, including five
contracts over the actual extracted Rust helpers. Complete fresh native audit:
67 contracts, 25 helper bindings, 11 modules, 675 local declarations, zero
unexpected axioms. Two existing compiler-generated constructor-index
implementations in the reference closure are unsafe; the new native module
has zero unsafe declarations. The existing 48 contract fingerprints
are unchanged. No promotion of whole-operation maturity or claim of full
historical proof audit. See `research/verification/round60-native-allocation.md`.

### Round 61: complete extracted bulk arena validation and binding

`NativeV4SpanLoop.lean`, `NativeV4ArenaLoop.lean` and
`NativeV4SlotBinding.lean` prove the actual extracted span update, outer
chronological validator, register table construction and combined admission.
In particular `admitted_runtime_slots_disjoint` concerns the actual returned
register table rather than a separately modeled layout. Both admission and
rejection are characterized against independent global specifications.
All 34 new public contracts were appended without modifying any of the 67
existing fingerprints. Three internal loop proofs are checked but not
permanent lock roots. The complete native audit covers 101 registrations,
29 algorithm bindings, 14 modules and 939 local declarations. No unexpected
axioms; three Lean-generated unsafe constructor indices (one newly generated
for the extracted `ArenaValidation` enum), no unsafe definitions in the new
proof modules. The heap/free-list planner itself, graph-to-certificate and
caller/execution correspondence are not claimed verified. See
`research/verification/round61-native-arena-validation.md`.

### Round 62: required logical layout and native admission

`NativeV4Requirements.lean` verifies both extracted certificate lookup loops
against an independent two-way specification. `NativeV4RequiredAdmission.lean`
proves the actual combined admission entry point and connects its result to
required-register existence, exact widths, absence, and nonaliasing of the
returned physical slots at overlapping requested lifetimes. Requirement
mismatch leaves the supplied scratch buffers unchanged. All 17 new public
statements were appended to the lock; the 101 previous fingerprints and 29
algorithm bindings are preserved. The complete native audit covers 118
registrations, 35 algorithm bindings, 16 modules, and 1,070 local declarations,
with zero unexpected axioms and three previously reported Lean-generated unsafe
constructor-index definitions. This is a verified checker for the supplied
logical requirements, not a proof of the graph liveness producer, the heap/free
list allocator, the caller, or the complete numerical executor. See
`research/verification/round62-native-required-layout.md`.

### Round 63: native graph scheduling and requirement production

Seven new extracted-function/bridge proof modules register 63 public statements
and 14 direct Rust contracts. Bulk graph activity and forward lifetimes have
exact terminating loop specifications on supplied normalized operand rows.
The shared read-event loop proves exact least-safe retention; earliest adjoint
arrival, export-prefix retention and exact requirement construction are also
refined. The cross-module bridge relates successful read batches and built
requirements to admitted runtime slot bounds and disjointness. It does not
assume the correctness of an unproved numerical executor, nor establish the
full graph-to-descriptor projection, reverse reachability/read selection or
executor control flow. See `research/verification/round63-native-schedule.md`.
The complete fresh audit passed 181 registrations, 49 bindings, 23 modules
and 1,491 local declarations, with zero unexpected axioms and the three
previously reported generated unsafe constructor-index definitions. All 118
prior specification fingerprints and 35 prior algorithm bindings are preserved.

### Round 64: exact reverse arrivals, endpoints and read-policy refinement

`NativeV4ReverseArrivals.lean` verifies the actual extracted descending loop
against a candidate minimum specification over the supplied seeds and reached
successors. `NativeV4AdjointEnds.lean` proves the complete endpoint scan;
`NativeV4ReverseReads.lean` characterizes all four normalized read policies;
`NativeV4ReverseBridge.lean` connects live source and destination adjoints to
nonoverlapping admitted physical spans. The complete fresh native audit passed
219 registrations, 56 bindings, 27 modules and 1,737 local declarations, with
zero unexpected axioms. The 181 earlier contract fingerprints and 49 prior
algorithm bindings are preserved. Four Lean-generated unsafe constructor-index
definitions are reported (the new one for `PrimalReadKind`); none is a new
handwritten proof definition. The source-to-descriptor dispatch, complete
reverse primal-read caller, actual zero-fill, seeding, accumulation and
execution are not yet fully refined. See
`research/verification/round64-native-reverse.md` for scope and remaining work.

### Round 65: native reverse lifetimes and adjoint initialization

`NativeV4ReverseLifetimes.lean` verifies the complete extracted reverse read
scan and its exact least-safe maximum-event table. `NativeV4Initialization.lean`
proves the actual generic span fill and due-event initialization loop, including
exact cursor and untouched-cell properties. `NativeV4InitPlan.lean` proves
projection of the admitted chronological allocation certificate and the actual
scalar seed routine. `NativeV4ExecutionSchedule.lean` proves relative source
addressing for admitted disjoint spans and composes logical retention, slot
admission and initialization to preserve previously initialized live cells.
The full audit passed 260 registrations and 65 bindings across 31 modules and
2,033 local declarations, zero unexpected axioms. All 219 previous fingerprints
and 56 bindings are preserved. Four previously reported Lean-generated unsafe
constructor-index definitions remain; no new handwritten unsafe definitions.
The complete public descriptor producer, evaluator caller/order, slice splitting,
score arena and floating/directional accumulation are still unproved. See
`research/verification/round65-native-execution-schedule.md`.

### Round 66: ordered accumulation and checked gradient export

`NativeV4Accumulation.lean` and `NativeV4WeightedAccumulation.lean` prove the
actual generic broadcast and weighted loops using explicit total primitive
method correspondence premises. The contracts preserve operand order and
repeated contributions without algebraic assumptions about rounding.
`NativeV4GradientCopy.lean` proves exact checked span copying and unchanged
cells outside the destination. `NativeV4GradientExport.lean` proves the actual
active-input export loop, exact widths and ordering, disconnected zero values,
complete successful output coverage and no stale cells. The complete audit
passed 289 registrations, 70 bindings, 35 modules and 2,260 local declarations;
all 260 earlier fingerprints and 65 bindings are preserved, with zero
unexpected axioms. Four previously reported Lean-generated unsafe constructor
indices remain; no new handwritten unsafe definitions. The initial audit
rejected an unused generated Debug formatter; removing that derive restored
verification without relaxing the axiom allowlist. The floating-point and
directional primitive instances, full executor and descriptor correspondence
are still open. See `research/verification/round66-native-accumulation-export.md`.

### Round 67: scalar arithmetic and exact binary64 negation

`NativeV4ScalarFormula.lean` proves the actual shared scalar lane dispatcher,
directional arithmetic and local derivative formula routines, conditional
on explicitly specified primitive method correspondence. `NativeNegateWord.lean`
and `NativeBinary64Negation.lean` establish exact sign-word and decoded rational
negation for every binary64 input word, including signed-zero bit behavior
and unchanged nonfinite classification. No concrete IEEE rounding proof is
claimed for the remaining operations. A minimal f64 probe passed Charon but
failed Aeneas translation; the exact probe and logs accompany the validation
archive. No allowlist change or new assumed primitive axioms. The fresh native
audit passed 310 registrations, 82 bindings, 38 modules and 2,428 local
declarations, preserving 289 earlier fingerprints and 70 bindings. Four
previously reported Lean-generated unsafe definitions remain, with no new
handwritten unsafe definitions. Complete caller, primitive, derivative-error
and executor integration remain unresolved. No L4 promotion. See
`research/verification/round67-native-scalar-arithmetic.md`.

### Round 68: finite binary64 certificate refinement

The extracted integer-only raw-word checker is independent of hardware
floating-point rounding. `certify_scalar_word_nearest` proves accepted words
satisfy the exact operation-specific sign/domain certificate and global
nearest-even magnitude criterion. Finite results only; bounded alignment may
reject a correct add/sub/FMA candidate. No default V4 replacement or complete
AD/rounding-error theorem. Fresh native audit: 364 contracts, 97 Rust bindings,
44 modules, 2,780 local declarations, zero unexpected axioms; all 310 prior
fingerprints preserved. See `research/verification/round68-binary64-certificates.md`
for the scope, oracle evidence and remaining work.

### Round 69: certificate-backed arithmetic carrier and local jets

`NativeCertifiedWord.lean`, `NativeScalarLocal.lean` and
`NativeCertifiedRounding.lean` connect the actual Rust checked carrier and
ordered local jets to the finite nearest-even certificate. The candidate
provider premise requires total return only, not numerical correctness.
The opt-in `Plan::checked_workspace()` calls those routines for shaped
arithmetic value/gradient/HVP execution. Complete public dispatch, actual
wrapper/access correspondence, representation boundary and graph-wide error
propagation remain unproved. No complete L4 claim. See
`research/verification/round69-certified-scalar-workspace.md`.
Fresh full audit: 379 contracts, 103 Rust bindings, 47 modules, 2,933 local
declarations, zero unexpected axioms. All 364 earlier specification
fingerprints and 97 algorithm bindings preserved.

### Round 70: complete scoped executable references

`DensityExpressionReference.lean` proves enclosure and seeded derivative
semantics of an exact-rational interval expression evaluator.
`ScalarDensityReference.lean` adds independently specified normalized scalar
Cauchy, lognormal, logistic, Bernoulli-logit, Poisson-log, gamma and beta
references, with value, first/mixed derivative enclosures and an absolute
candidate acceptance test on admitted domains. `ExecutableOptimizationReference.lean`
proves exact-rational eager scalar folding and ordered pure chunk/tail lane
outcomes. These references do not establish native numerical or instruction
correspondence. Fresh audit: 13/13 cases, 135 registered statements including
25 new, 679 local declarations, zero unexpected axioms. Three generated unsafe
declarations are reported; no handwritten unsafe code was added. All 39
scoped maturity entries now reach L3. Prior native evidence is unchanged and
hash matched; no native L4 promotions or fresh complete native audit.

### Round 71: signed arithmetic and graph-radius theorem

`NativeNearestError.lean` and `NativeSignedError.lean` establish signed local
rounding error in real units. `NativeArithmeticTrace.lean` refines the public
Rust raw-word checker, including all input and row scans. The
`NativeTraceBudget.lean` composition theorem establishes bounds for every
admitted register and exact denominator/root domains when the radius
recurrence and margin conditions hold. It does not establish that the
shaped AD workspace emits that exact derivative trace, nor does it refine
an executable radius checker. All 39 scoped groups remain at L3; no complete
L4 claim. Fresh full native audit: 399 contracts, 107 bindings, 51 modules,
3,211 local declarations, no unexpected axioms. Earlier 379 contracts and
103 bindings preserved. See `research/verification/round71-signed-arithmetic-trace.md`.

### Round 72: executable arithmetic budget and binding

`NativeExecutableBudget.lean` implements the rational decoding, local
roundoff and perturbation calculations, margin checks and independent radius
table checker. `NativeTraceBinding.lean` proves the extracted Rust prefix and
output scans and the combined executable Lean certificate gate, including
its bound against `programExact`, which is independent of candidate words.
`NativeLocalReal.lean` identifies the exact-real specialization of the
existing local Rust formulas with classical first and second derivatives.
The executable checker is sound on acceptance; actual shaped AD graph-to-
trace generation and result register correspondence remain open. No L4
promotion. Fresh audit: 420 native contracts, 110 bindings, 54 modules,
3,382 declarations, zero unexpected axioms, all 399 prior fingerprints and
107 bindings preserved. Four pre-existing generated unsafe declarations
remain in the dependency closure; the three new modules have none. See
`research/verification/round72-executable-budget-trace-binding.md`.

### Rounds 74--77: shared reference and shaped observed-output certificates

The direct scalar tape compiler proves shared-register semantics and
chronological allocation, equivalence to the old reference in exact-real
arithmetic, and domain validity on acceptance. An independent shaped
arithmetic model is refined to the scalar tape, including coordinate
partials and HVPs. The batch gate certifies each observed native word
against the exact reference with an independently specified tolerance,
without assuming equal floating-point schedules. This is a separate
on-acceptance guarantee, not a proof of all public Rust API calls or
mandatory gate invocation. Fresh incremental audit: seven new modules,
57 source-hash-matched baseline modules, 550 contracts, 110 bindings,
4,334 declarations and zero unexpected axioms; all 476 prior contracts
preserved. The native runtime is unchanged. No strict whole-group L4
promotion. See `research/verification/round74-77-shared-shaped-output-budget.md`.

### Rounds 78--81: request, gate and native release

`NativeCertifiedRequest`, `NativeCertifiedGate` and `NativeReceiptBinding`
prove canonical public request binding, sound batch acceptance, and the
freshly extracted Rust release function's mandatory receipt call and
exact original output vector on successful release. Authentic receipt
transport and exact radius decoding are explicit premises. No proof is
claimed for the whole Rust public descriptor/packet/IO path or universal
native schedule correctness. The certified API is opt-in and resource
bounded. Strict whole-group L4 promotion is withheld. See
`research/verification/round78-81-certified-workspace.md`.
Incremental audit: 4 freshly audited modules, 63 prior source-hash matched;
567 registered contracts, 112 extracted Rust bindings, 4,646 declarations,
zero unexpected axioms, 550 prior fingerprints and 110 bindings preserved.

### Round 90: complete scoped native exact negation

The direct public raw binary64 word API evaluates scalar negation and
chains of successive negations with exact value, directional derivative,
gradient and HVP. Total extracted-function proofs establish exact outputs
for all finite input/direction words and every `u64` chain length, and
explicit rejection of nonfinite words. No receipt or numerical provider
premise is needed. This is a separate complete scoped L4 entry, not a
promotion of the whole `neg` group or existing V4 graph callers. See
`research/verification/exact-negation/README.md` for the precise scope and
fresh audit command. The broader 39/39 reference L3 and 0/39 whole-group
L4 counts remain unchanged.

### Rounds 113–115: atomic matrix-vector AD and composition

The direct exact raw-word `exact_matvec_all` API refines the entire
fixed-seed value/JVP/VJP/HVP array, including the independent acceptance
policy, output extent and order, and every classical coordinate contract.
Its bound is 1,048,576 pairs; heap allocation failure is outside the
modeled semantics. `exact_matvec_binary` refines a selected pair of rows
from the same active matrix-vector product through add/sub/mul, including
shared rows and classical JVP. The active-cotangent APIs refine the
coordinate pullback and its directional derivative, with independent
calculus for differentiable seed curves. Seed provenance, arbitrary
SSA/DAG reverse schedules, active-seed whole-array materialization,
rounded arithmetic and V3/V4 lowering remain open. See the three
`research/verification/exact-matvec-{all,graph,dynamic}/README.md` files.

### Rounds 116-120: active-seed arrays and exact SSA

`exact_matvec_active_all` has complete scoped native refinement for the
whole active-seed output, including each classical coordinate guarantee.
`exact_ssa_forward` has complete scoped native refinement for a
chronological nonempty tape of up to 1,048,576 positions, with all-active
leaves and add/sub/mul: every accepted pair matches the independent
real-curve value and classical directional derivative. Both use exact
ordered rejection policies and independent locked proofs. The new
`exact_ssa_ad` and `exact_matvec_ssa_ad` reverse/HVP paths have native
implementations, generated extraction snapshots and independent numerical
regression tests, not complete native proofs. Reverse policy, classical
adjoint correspondence, seed provenance and integrated HVP composition
remain formal obligations. There is no general rounded or whole-group L4
claim. See the `exact-ssa` and `exact-matvec-ssa` verification directories.

## Rounds 137–140: extended matrix policy and rounded interval foundations

The nine-operator matrix wrapper composes the existing exact row, scalar SSA,
active-seed and export policies. Native admission/ordering and independent
real chain-rule results are separate from the final classical integrated
matrix theorem. The experimental rounded SSA path uses finite word estimates
and outward endpoints, with exact-real interval lemmas for primitive
arithmetic, pair accumulation and conditional absolute error. The native
endpoint representation, local graph jets, complete traversal and graph-wide
classical enclosure remain to be refined. Neither fresh extraction nor the
Decimal regression oracle alone establishes a numerical certificate.

## Round 150: scoped rounded scalar SSA classical refinement

The direct native rounded scalar SSA forward and AD APIs have locked
successful-result contracts for classical values and JVPs, the classical
input gradient and HVP (directional derivative of each coordinate partial),
and componentwise absolute error radii defined on the real interpretations
of the returned finite binary64 estimates and bounds. These contracts are
proved by the independent real graph calculus and the previously locked
native traversal and interval refinements. They do not prove complete
admission/rejection equivalence or whole-group L4. The official audit runs
`run_rounded_ssa_classical.py`, which rebuilds the round 149 dependency
chain from fresh extraction before auditing the 38 classical targets. See
`research/verification/rounded-ssa-classical/README.md` for the precise scope.
