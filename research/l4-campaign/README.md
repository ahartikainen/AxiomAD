# Whole-library L4 expansion — campaign 01

This campaign builds on the registered `bounded_rounded_ssa_exact_policy_words`
path (fresh run 49085493349). It does not change the existing proof locks, native
sources, public Rust API, maturity registry, or the successful registration.

## Run the campaign

Use the existing **AxiomAD proof batch** workflow with `manifest=current`.
The manifest `research/proof-batches/l4-expansion-01.json` has three independent
checks. It is not a native extraction audit for the new staged code.

Locally (Lean 4.36.0, Rust 1.100.1, Python 3):

```sh
python research/proof-batches/l4-campaign/review.py --output /tmp/l4-live.json
python research/l4-campaign/plan_campaign.py --live /tmp/l4-live.json --output /tmp/l4-plan.json
python research/l4-campaign/test_plan_campaign.py
python research/l4-campaign/run_reference.py --output /tmp/l4-reference.json
python research/l4-campaign/run_seeded.py --toolchain 1.100.1 --output /tmp/l4-native-tests.json
```

Use new output filenames for subsequent runs. `--live` is optional only for an
offline historical planning report. In CI it is required. The baseline includes
1,341 obligations and links to the 1,368 historical proof targets. The planner
retains each obligation, refuses missing IDs, cycles and invented closure, and
reports newly discovered work or contract drift. It does not infer a native
proof from a passing reference theorem or test.

## Implemented and tested in this patch

* Dense arbitrary output seeds (including direct input slots, intermediate
  slots, all-zero seeds, and directional changes in seed weights). All input
  and seed words must be finite even if inactive. Inactive inputs retain their
  primal values, have positive-zero directions, and have positive-zero
  exported adjoint pairs. Every instruction executes, even on an unseeded
  branch. A successful result contains the complete tape and adjoint trace.
* Row-major matrix-vector composition using scalar multiply and ordered sums.
  Shared vector input coordinates are not duplicated. Positive rows/columns
  only; zero axes are explicitly outside this staged policy. Check the total
  extent before allocating or appending instructions.
* One-dimensional nonempty product, cumulative sum, mean, and sample standard
  deviation (`n >= 2`, denominator `n-1`). Count words use exact bounded
  integer encoding. Mean and SD append inactive constants. SD uses the
  strictly positive variance-enclosure square-root policy, so zero variance
  and other conservative interval failures are rejected. Product and sums
  use a fixed left-to-right operation order. No claim of arbitrary shaped or
  optimized reduction overload support.
* Exact-ring reference VJP and directional VJP identities for variable seeds,
  activity projection, product and sum jets, centered-square directional
  terms, prefix composition, row/index bounds, nonaliasing, and reverse order.
  The imported `AxiomAD.HigherOrder` proof concerns the exact polynomial graph
  reference, not the new native rounded execution. Neither the new shape
  lemmas nor tests prove the full actual allocator/scheduler.

The Rust child is deliberately staged: the test runner copies 10 original
source files into a temporary directory after checking each against the
registered release provenance, appends the child module declaration to the
**temporary** rounded SSA file, compiles it, and runs its tests. This uses the
actual existing primitive/forward/reverse implementation without altering the
registered production path. Later integration into the public crate requires
fresh extraction, an independent exact acceptance/rejection relation, and a
reviewed proof-lock migration; copying or changing code is not certification.

## Complete L4 workstreams

The historical obligation snapshot is the detailed specification of every
known open item (not merely the table below). `plan_campaign.py` schedules the
actual dependency graph into ten historical waves and generates the complete
per-item plan. Live inventory may add more items or waves. The following
workstreams can develop in parallel where their dependency edges permit it:

| Workstream | Required closure evidence |
| --- | --- |
| Public scope / trusted boundary | All native, Python, FFI, compiler and importer entry points, shapes, modes, overloads and callers inventoried; assumptions and exclusions explicit. |
| Shared shape and memory | Independent shape/index/broadcast/size contract, actual checked layout and free-list allocation, initialization and lifetime/aliasing refinement, checked resource rejection. |
| Graph activity and schedules | Actual typed lowering, operand validity, all output seeds, inactive inputs, repeated indices and ordered primal/reverse execution, independent admission and result mapping. |
| Primitive numerical provider | Bit representation, signed zeros, nonfinite behavior, all supported float formats and casts, exact or rigorous numerical error contract for each provider; actual trace producer and consumer linked. |
| Structured execution and reductions | Matrix/tensor operations, solve/factorization, broadcasts, gathers/scatters, reductions and structured GLM graphs; per-overload value/JVP/VJP/HVP and numerical error propagation. |
| Probability kernels | Missing and existing densities/mass functions, vectorization, domain and boundary policy, normalized/stable formulas, all active arguments, numerical provider and fused kernel correspondence. |
| Elementary/special functions | Range reduction, approximation or verified fail-closed evaluator, error radii for value and derivatives; gamma/beta families, Gaussian, Bessel, Lambert W, hypergeometric/Owen T and other covered functions. |
| Quadrature / ODE | Explicit solver, step/admission/stopping policies, approximation and sensitivity error, resource and nonconvergence behavior. |
| Optimizer / compiler | Actual source-to-typed-IR lowering, rewrites, fixed-data folding, fusion, QR/statistics, eager failure semantics and error-budget preservation. |
| Runtime and interfaces | Native dispatch, buffers and FFI/Python ownership and shape mapping, optimized SIMD/parallel paths or explicit exclusions, public error semantics. |
| Certification | Fresh locked extraction and Lean kernel replay, declared premises and axiom checks, exact source/theorem/dependency fingerprints, numerical regressions, mutation tests, whole-group and whole-library registry reconciliation. |

## Native proof obligations for the staged code

1. Prove bounded tape/seed/activity admission and exact finite-word rejection;
   prove the integer count encoding, including every admitted count.
2. Extract the masked-input construction and dense seed initialization. Prove
   their exact policies and numerical match to independent real reference
   lists, including signed zeros and invalid lengths.
3. Compose the existing exact forward and reverse traversal contracts with
   the new initializer and projection; prove exact result/rejection plus
   real interval, classical VJP and directional-VJP enclosure for the expanded
   nine-opcode graph. Fixed seeds give HVP; directional seeds add `J^T dw`.
4. Extract and verify the actual matvec and reduction graph builders, including
   checked extents, chronological instruction sequence, output register order,
   constants and every rejection. Prove actual generated scalar graphs refine
   independent matrix/reduction reference semantics. Cover each exposed
   overload separately; no proof by testing equivalence on finite samples.
5. Integrate the native API and fresh proof dependency graph, add mutation
   challenges and independent numerical oracles, and migrate locks explicitly.

The remaining historical implementations and all other scope closure items
remain open. The four staged reduction algorithms do not remove their
implementation obligations until actual public integration and review.

## Expansion 02: native admission and activity primitives

The preceding CI run `49097095535` passed all three expansion-01 shards;
its live inventory still contains 1,341 obligations without missing or changed
contracts. This follow-up adds fresh extraction of `seed_policy.rs`, the exact
helper used by the staged `seeded.rs` child. Seven total WP contracts prove
finite-word classification, input direction masking, tape admission, bounded
integer addition/multiplication, matrix product extent and reduction extent.
Success and rejection are both specified; the seven theorem signatures have
no additional propositional premises. The staged graph builders use these
helpers, but their loops and the complete AD wrapper are not yet refined.

The `seed-policy.lock.json` is a new candidate lock, independent of all
registered production locks. It binds the pinned toolchain, source files,
extracted source and every local declaration's kernel type/definition. The
runner audits both modules, rejects new axioms or partial declarations,
allows only the generated enum constructor-index helper (not in proof
closure), and requires five separately extracted negative controls to fail
concrete WP proof obligations. The lock was derived from repeated successful
local positive audits; the full negative-control campaign must pass in CI.

The shared positive-dimension matrix product plan also implements matrix-vector
and dot products; sum is added to the existing nonempty reduction plan. Input
and output layout is row-major with left cells followed by right cells.
All arithmetic order is explicitly left-to-right, not an optimized BLAS
claim. Shape admission is exact within the declared bounded scope, but
allocation and numerical acceptance of the full graph are not proven by
shape admission. Sample SD rejects insufficient or nonpositive-variance
inputs under the existing policy.

Run the existing proof-batch workflow with `current` for the four checks.
Old manifests and evidence remain historical at their original commits.
The current native test audit binds the exact same policy source hash as the
fresh native helper proof audit. No whole-library obligation is promoted or
removed by this patch. The complete input/seed loops, reverse projection,
integer count encoding proof, graph-lowering refinement, independent classical
numerical enclosure and public API/lock integration remain open.

## Expansion 03: checked operand and tape indices

Run `49106751491` passed all four expansion-02 checks. The archived
native audit matched all 224 declaration fingerprints and rejected all five
semantic negative controls. Its proof coverage remains native helpers only.

This batch adds `layout_policy.rs` and uses its checked functions in the
actual staged matrix builder and in the common append helper for matrices
and reductions. The native contracts specify the exact row-major offset,
relative-to-absolute arena offset and next tape target, including rejection
for out-of-span or nonchronological operands and overflowing arithmetic.
Two bounded arithmetic lemmas are reproved for the new extracted module.
The original seed-policy source and lock are unchanged.

The independent `LayoutSchedule.lean` model establishes the bounds and
ordering of multiplication and accumulation targets, disjoint matrix input
regions and output blocks, and final output positions. It does not assert
that the Rust Vec construction loop implements the entire reference model.
The staged regression suite checks exact instruction order and output slots
for small shapes, as well as boundary and malformed append rejection.

`current` schedules the original four checks and two new audits. The new
native report is tied to the exact Rust layout source hash in the manifest;
the Rust test report binds the same layout helper bytes. The reference report
is independently tied to the mathematical schedule source. This
stage does not certify allocations, complete graph construction, the AD
wrapper, integer count encoding, numerical enclosure, or public integration.
No whole-library obligation is removed or automatically promoted.

## Expansion 04: complete reference loop contracts and exact regression controls

Run 49133000367 executed the repaired layout runner successfully, including
all three fresh extraction mutation challenges and all 74 declaration
fingerprints. Its outer JSON gate failed only because the previous repair
changed `layout-policy.lock.json` without updating the expansion-03 manifest's
lock hash. The corrected expansion-03 manifest and the new expansion-04
manifest pin the actual repaired lock bytes. No native lock is changed here.
The expansion-04 preflight checks every pinned report hash against its file
and verifies all locked source hashes, before either native helper audit.

`ExpansionLoops.lean` establishes 33 independent mathematical contracts:
integer-halving loop termination and exact normal binary64 count decoding;
input masking and rejection, pointwise preservation and adjoint suffix frames;
reduction instruction positions and full independent chronological list models
for prefix operations, mean and sample SD. These are reference theorems, not
Rust-loop refinement. In particular, the count theorem uses natural-number
bit operations and the loop model; the native fixed-width and cast semantics
still need to be connected by extraction and a kernel-checked correspondence.

The additional staged regression runner checks all 1,048,576 admitted counts
using independent integer decoding, every opcode and operand of the five
reduction plans for small and maximal admitted shapes, signed-zero input and
seed preservation, and nonfinite/shape rejection. It recompiles three incorrect
staged Rust variants and requires the intended assertions to fail. These are
compiled Rust regression challenges, not Lean mutation proofs. Existing native
sources and staged Rust algorithms are unchanged. The manifest replays all six
previous checks and adds three independent checks, with no new workflow.

Run `current` with the usual Proof Batch workflow. Local additions:

```sh
python research/l4-campaign/run_expansion_preflight.py --manifest research/proof-batches/l4-expansion-04.json --output /tmp/expansion-preflight.json
python research/l4-campaign/test_expansion_preflight.py
python research/l4-campaign/run_expansion_loops.py --output /tmp/expansion-loops.json
python research/l4-campaign/run_expansion_regressions.py --toolchain 1.100.1 --output /tmp/expansion-regressions.json
```

All 1,341 historical obligations and the registered scalar L4 scope are
unchanged. Complete extracted-Rust count, builder, input/seed and AD wrapper
refinement, numerical correspondence and public integration remain open.

## Consolidated expansions 05–07 (partial closure)

The current manifest retains all nine expansion-04 checks and adds three
independent checks. The new native audit extracts exact declaration bodies from
`seeded.rs`, the byte-verified native baseline and `seed_policy.rs`; only helper
visibility changes in the isolated translation unit. It proves count conversion,
input masking, adjoint projection and the reduction prefix. The new lock pins
source bytes, extracted definitions, proof types and declaration fingerprints.
The original scalar registration and seed/layout locks are unchanged. Generated
codegen helpers in the unchanged independent reference module are explicitly
inventoried and excluded from the native theorem dependency closure.

The staged extrema entry point recomputes the winner on each evaluation and
rejects equal extrema (including opposite signed zeros). All inputs and seeds
must be finite. This is a staged candidate with regression evidence, not a
verified production min/max implementation.

`StructuredADLifetime.lean` establishes exact polynomial coefficient and pairing
identities for weighted matrix products, activity projection, and a mathematical
serial reverse schedule. It does not certify the actual allocator, native matrix
builder, classical derivative implementation or floating-point error radii.
The native wrapper, complete mean/SD and matrix builders, numerical enclosures,
production integration, memory allocator refinement and ledger closure remain
open. No obligation is marked certified merely by a passing helper proof.

## Expansions 05–07 closure continuation 01

The new manifest retains the preceding twelve checks and adds two independent
checks. It uses the same manual `current` dispatch and compact combined ZIP.
No previously locked native source or registered L4 scope has changed.

`structured_workspace.rs` is a standalone staged module, extracted byte for
byte with the pinned Charon/Aeneas toolchain. Five native contracts establish:

- exact selected-output dense seed initialization, including rejection;
- exact contiguous arena boundaries, capacity and boundary-count rejection;
- exact region widths, bounds and pairwise nonoverlap (zero-width spans occupy
  no cells);
- the complete sample-SD suffix including mean division, centered squares,
  variance division and final square root, matching `ExpansionLoops.lean`;
- chronological operands, exact suffix length and final tape coordinate.

`structured-workspace.lock.json` pins the generated definitions, mathematical
specifications, audited theorem types, toolchain revisions and all relevant
source bytes. The audit explicitly excludes generated codegen helpers from the
registered theorem dependency closure. It does not certify heap allocation
failure behavior, machine code, a general reusable arena allocator, numerical
SD accuracy or the public seeded AD wrapper.

`structured_next.rs` integrates the native components as alternate staged
entry points: selected-output AD, a complete SD plan composed from the earlier
verified prefix and new suffix, and a complete matrix plan with checked region
boundaries. The adapters, including opcode translation and matrix cell loops,
are regression-tested rather than proved end to end. Tests compare against the
previous staged builders for small and boundary shapes and check dense seed
results, rejected inputs and exact capacity. Three compiled Rust mutations
must fail their specific assertions. No existing certified API is modified.

The manifest preflight also checks the new source, adapter, test and lock
pins while retaining compatibility with all earlier expansion manifests.
All historical whole-library obligations remain open until their complete
native, numerical and production integration evidence is registered.

### Closure 03: reuse the certified scalar AD proof chain

`l4-expansion-05-07-closure-03.json` retains the 16 earlier checks and
replays exactly the 61 previously successful proof candidates required by
`IntegrationInputTracePolicy`, `IntegrationGuardedForwardPolicy` and
`IntegrationReversePolicy`. The same shard builds the locked classical
native support once. No production implementation, official certification
lock or historical candidate statement is changed.

`SeededCoreComposition` composes the actual previously extracted
`rounded_ssa.input_trace`, `rounded_ssa.forward` and `rounded_ssa.reverse`
functions in Lean. Its dense seed core rejects inconsistent, empty or
oversized tape extents, and proves exact rounded results against the
existing independent list evaluators (including rejection). The successful
result encloses the primal/tangent recurrence and weighted coordinate
partials and their directional derivatives, using the existing classical
node/step calculus and error-radius theorems. Weights may change along
the supplied direction but are held fixed in each coordinate partial.
For fixed weights this is the usual weighted Hessian-vector product.

This is a composition of extracted primitives, not yet extraction of the
whole Rust `seeded_ad` adapter. Input masking, final activity projection,
complete matrix construction, the production allocator and registration
remain distinct native correspondence obligations. The normalized-order
module proves rank preservation, exact ordering and equality of the
mathematical bit adapter (including opposite signed zeros), and reuses the
existing native `order_key` contract on a canonical input. Finite-word
validation and extraction of the complete extrema adapter are not claimed
by that module. Whole-library L4 remains open.

### Closure 06: complete native extremum preparation

The new `extrema_preparation.rs` component composes the exact previous
finite-key array, unique minimum selection, and selected-seed initializer.
It checks activity length, classifies every supplied input/direction word,
rejects a tied winning key (including opposite signed zeros), and returns
one winner and a complete dense seed array. Maximum uses reversed finite
keys. `prepare_extremum_spec` proves the extracted combined function's
exact admission, rejection, strict winner, and pointwise seed relation. The
seed payload is generic: numerical validity of the weight and actual AD
execution are still checked by the downstream rounded AD core.

`run_closure06.py native` freshly extracts the combined Rust component and
replays six relevant prior targets from their locked source bytes, relocating
only the imports/namespaces and excluding unrelated grid/dot/SD/arena proofs.
The new lock fingerprints all local definitions/theorem types and the runner
checks the dependency closure, permitted axioms and zero extra propositional
premises. Two fresh-extraction mutations must fail the exact wrapper proof:
inverted activity shape and swapped weight/zero. Reusing the audited support
modules for those probes requires all extracted non-wrapper bytes to match
exactly; the unmutated renamed wrapper must pass first.

The staged `extrema_prepared_ad` adapter converts native input words, calls
the preparation component, and invokes the unchanged `seeded_ad` core. Its
outer conversion and complete AD invocation are regression-tested, not
native-refined. The 43-test suite includes six new tests, independent
floating-point ordering and seed oracles, exact capacity, all activity
patterns on the small three-input cases, and invalid-weight rejection. Three
compiled mutation variants must be rejected by their intended assertions.

The current manifest contains two independent checks only. The production
registry, previous proof locks and 1,341 whole-library scope obligations are
unchanged. The full seeded AD wrapper, outer extrema adapter, full matrix
adapter, production allocator and broader registration remain open. The
README atlas is regenerated with both new targets pending hosted evidence;
record the successful full batch using `scripts/update_verification_progress.py
--record-run RUN_ID` after it completes.

### Closure 07: exact composition of the actual native seeded AD wrapper

The previous Closure 06 full batch passed (run 49525613790). This round
extracts the exact `seeded_ad`, `mask_inputs`, and `project_inactive` bodies
from the staged `seeded.rs` child, together with the unchanged rounded core
and the ten hash-checked registered native baseline source files. Only the
unrelated child declarations are omitted from this isolated extraction. The
Rust API and established locks are unchanged. Nine earlier extraction
snapshots (202 declaration blocks) are compared byte-for-byte, and the dense
core expression is checked against the previously reviewed Closure 03
proof template. The same native `ActiveWord`, `Instruction` and bounded
pair types are used throughout; no conversion premise is required.

The new kernel theorem `seeded_wrapper_exact` gives equality of the complete
extracted Rust wrapper with an independent activity/list specification
composed around the actual rounded core. It proves exact shape admission,
finite input validation, positive-zero inactive directions, input length
preservation, unchanged dense seed traversal, and exact prefix projection
of inactive adjoints. Native core rejection and Result failures propagate
unchanged. Seven earlier admission, mask, projection and reference
contracts are replayed in the combined extraction; three new theorems
establish exact mask, projection and wrapper correspondence. Negative
controls freshly extract modified wrapper bodies; a positive rename probe
and byte-identical supporting definitions guard against false positives.

The classical and independent numerical dense-core proof from Closure 03 is
historical evidence, not freshly replayed by this incremental audit. The
new equation is a native wrapper composition theorem, not yet a unified
end-to-end classical/numerical certification or proof of the public
production adapter and allocator. The next step is to transport the
reviewed dense-core acceptance and error-enclosure theorems across this
exact equation and discharge final activity/shape and registration gates.
No whole-library obligation is promoted by this batch. The README atlas
records Closure 06 as passed and displays the two new audit tasks as pending
until the hosted Closure 07 proof batch completes.
