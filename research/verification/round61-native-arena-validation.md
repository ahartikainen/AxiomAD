# Round 61: extracted arena validation and execution-table binding

## Scope

The bulk `pack` planner still uses its existing heap and first-fit free list.
It now hands its actual `LayoutEntry` records to `admit_layout`, which both
checks the physical certificate and constructs the `Span` table used by the
executor. `LayoutEntry` is re-exported at its previous public `v4_bulk` path;
`Span` is crate-private. No separate unverified register-to-span assignment
is retained in `pack`. The validator uses the existing per-cell expiration
and span/lifetime guards. It is linear in the number of records plus the
number of covered cells; register binding adds one linear record pass, with
no new heap buffer. No speedup is asserted without preparation benchmarks.

The checker accepts a certificate exactly when all nonempty spans fit,
starts are chronological, each inclusive lifetime is valid, and each covered
cell is compatible with every earlier allocation and the initial cell state.
The binding additionally requires in-range, initially vacant, unique logical
register IDs. On rejection the mutable scratch buffers may have been partly
updated; the actual caller discards them. These are total contracts in the
pinned Charon/Aeneas machine model, not claims about OOM, Rust compilation,
LLVM, or arbitrary native hardware.

## Proofs

| Module | Public locked contracts | Scope |
|---|---:|---|
| `NativeV4SpanLoop.lean` | 7 | Exact per-span acceptance, length, prefix invariant, unchanged outside cells |
| `NativeV4ArenaLoop.lean` | 10 | Entire chronological validator, independent all-pairs admission, exact expiration summary |
| `NativeV4SlotBinding.lean` | 17 | Entire slot-binding loop, combined native admission, unique and exact register mapping, disjoint actual live slots, rejection |

The three internal loop proofs (`span_loop_spec`, `validator_loop_spec`,
`bind_loop_spec`) are compiled and audited but intentionally not public lock
roots: the protected top-level guarantees remain invariant when an equivalent
implementation changes the loop shape. The four newly bound Rust algorithms
are `advance_span`, `validate_spans`, `bind_layout_slots`, `admit_layout`.
The three proof modules are freshly extracted dependencies, not replacements
for actual Rust bodies. All 67 preceding contracts and algorithm bindings
are preserved by the append-only integrity gate. The new generated enum
has an existing Lean compiler convention, the unsafe constructor-index
implementation `native_guards.ArenaValidation.ctorIdx._impl`; it is reported
by the audit. No new proof module has unsafe declarations.

Fresh full native audit: 101 registered contracts, 29 algorithm bindings,
14 modules, 939 local declarations, no unexpected axioms. The reference
closure also has the two previously reported generated unsafe constructor
indices. This is a scoped native audit, not a fresh historical research or
FloatSpec registry audit.

## Regression and mutation challenges

The Rust suite has 100 tests (all debug tests passed); strict all-targets,
all-features Clippy passed. New tests include 1,600 span-bound/expiration
combinations and 262,765 independent small-arena certificate cases (including
empty, single, pair and valid-entry triple sequences). The latter compares
against a direct pairwise range/lifetime predicate and checks the actual slot
and expiration tables. Further tests cover pre-existing occupied cells and
slots and bad register IDs. Test cases do not replace the universal proofs.

Three extraction-backed mutation challenges now target the new loops:
write the first instead of the last expiration, invert span admission in
the validator, and substitute offset for span width in the table binding.
The classifier requires successful generated-module compilation and an
error within the designated Lean theorem (including private theorems).
The accompanying validation evidence records the outcomes of each run.

## Remaining proof obligations, in order

| Scope | Proved | Missing |
|---|---|---|
| Bulk physical arena | Complete extracted validator and per-span loop; exact accepted layout nonaliasing | Prove complete Rust `pack` caller, scratch allocation/initialization and input lifetime list to certificate correspondence |
| Bulk register table | Complete extracted binding and combined admission; actual returned live slots disjoint | Prove that all required graph registers/lifetimes/widths are supplied and all execution steps consume precisely this table |
| Allocator | Exact span split/coalesce, admitted certificate safety | Heap expiry/sorting, free-list search, in-place merge/truncation, allocation completeness/resource behavior; not yet a total allocator refinement |
| Scalar arena | Local native guards and conditional trace theorem | Full multi-arena scalar validator, allocation/table correspondence |
| Typed graph | Admission helpers, exact-real reference semantics, binary activity | Native instruction inference, whole-graph shape/activity and SSA induction |
| Schedule | Event bounds, last-use retention, dense adjoint assignment | Whole forward/reverse schedule and liveness correspondence, adjoint initialization and accumulation |
| Machine arithmetic | Word classification and decoder bridge | IEEE arithmetic operations, rounded errors and conversion/exception semantics |
| AD | Exact-real and executable reference results | End-to-end native forward, reverse, HVP and structured AD refinement |
| Providers/optimization | Bounded numerical providers and mathematical contracts | Certificate/runtime binding, elementary and special function error, fused/SIMD/mixed-precision/compiler correspondence |
| Integrity | Native contract locks, local fresh audit and mutation gate | Remote CI/branch protection, verified compiler/FFI and signed provenance |

The 39 whole-operation maturity levels are unchanged; `memory-arena` retains
its reference level 3 because the entire caller/execution path is not yet
verified. The reviewed operator inventory has not gained new operators
(18 available, 8 composed, 47 bounded, 69 building blocks, 25 missing).
Next priority: close the input-lifetime-to-certificate and caller boundary,
then the typed graph/schedule proofs. The independent certificate checker
allows us to establish safety even before proving the heap allocator complete.
