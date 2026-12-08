# Round 59: native V4 admission and arena refinement

## Scope and trust boundary

The shared Rust module `research/runtime/rust/src/native_guards.rs` now
contains the integer, activity, lifetime and span helpers used by the typed
scalar V4 and shaped V4 implementations. Charon extracts the actual file,
not a separately authored model; Aeneas generates `NativeGuards.lean`.
The 14 public statements in `NativeV4Admission` give total contracts over
the modeled Rust scalar and Option types. They use Aeneas's checked machine
arithmetic specifications and discharge the reverse/export event overflow
conditions under the actual resource cap. Both runtime callers use the
extracted helpers. No new floating-point arithmetic policy is introduced.

| Extracted Rust helper | Lean theorem in `NativeV4Admission` | Runtime integration |
|---|---|---|
| `prior_reference` | `prior_reference_spec` | scalar/bulk SSA operand admission; bulk output |
| `register_count_valid` | `register_count_spec` | scalar graph preparation |
| `vector_width_valid` | `vector_width_spec` | bulk shape width |
| `category_valid` | `category_valid_spec` | scalar category type |
| `category_member` | `category_member_spec` | scalar categorical value |
| `activity_valid` | `activity_spec` | scalar input activity |
| `lifetime_valid` | `lifetime_spec` | scalar/bulk chronological layout checks |
| `lifetime_reusable` | `reusable_spec` | scalar/bulk arena planners |
| `cell_advance` | `cell_advance_spec` | scalar/bulk validator expiration updates |
| `layout_end` | `layout_end_spec` | bulk validator before slicing |
| `matrix_extent` | `matrix_extent_spec` | bulk MatVec, fixed normal and GLM matrix admission |
| `reverse_event` | `reverse_event_spec` | scalar/bulk reverse schedule |
| `export_event` | `export_event_spec` | bulk gradient export |
| `signed_add` | `signed_add_spec` | scalar integer SSA forward execution |

`NativeV4Consequences` registers 18 further theorems. They connect the
extracted functions to exact register counts, nonempty category domains,
real-only activity, complete span admission/rejection, all valid element
indices, half-open `BulkArenaContracts.block` allocations, strict reuse,
row-major matrix indices, reverse-event ordering and the export event.

`NativeV4ArenaTrace` registers seven theorems. It discharges the earlier
`ChronologicalArena` check from a `NativeTrace` whose steps are successful
extracted bounds, lifetime and expiration updates. This entails global
pairwise safety, no simultaneous live aliasing and logical/physical value
preservation for the model's admitted write sequence. The whole Rust
validator loop, Vec/slice behavior, key/capacity provenance, completeness of
span expansion to individual cells, and binding of actual native execution
values/events to the trace are NOT yet proved. `NativeTrace` is a conditional
contract, not an extracted loop or an independently checked runtime trace.
The pure helper extraction does not establish rustc/LLVM or machine-code
correctness. The Rust `to_bits` bridge and all native real-number/IEEE
arithmetic and special-function correspondence remain open.

The 39 newly registered named native theorems are maintained separately from
the ordinary 296-case Mathlib registry (2327 theorems) and 77 FloatSpec
registrations. The preexisting six shared guard and three binary64 decoder
bridge contracts plus these 39 give 48 named native-refinement registrations.
Do not add generated declarations or re-audited reference theorems to the
new-proof count. No operation group is promoted to full native refinement.

## Reproduction

Use Lean 4.36.0, the pinned Mathlib cache, Aeneas
nightly-2026.12.07-7d2dc39, Charon e24d723784bbaf54f33165d3b50ef1fe056de168,
and the nightly Rust 2026-11-25 distribution. The runner now has a focused
`--v4-only` mode in addition to the existing full default. Both modes
re-extract the original source and rebuild their proof dependencies in a
fresh directory. The report lists each registered proof, local declarations,
axioms and premises, source hashes and tool versions.

```sh
python scripts/run_native_refinement.py --mathlib "$MATHLIB_HOME" \
    --aeneas "$AENEAS_HOME" --nightly "$CHARON_NIGHTLY_HOME" \
    --output native-v4-refinement-report --v4-only --timeout 120
(cd research/runtime/rust && cargo test --offline)
(cd research/runtime/rust && cargo test --offline --release --features avx512)
(cd research/runtime/rust && cargo clippy --offline --all-targets --all-features -- -D warnings)
```

Fresh local V4 closure: all eight modules passed. The three new modules
contain 39 registered theorems (162 local declarations, 121 local theorem
declarations including generated/private helpers), with no unexpected
axioms or unsafe declarations in the new modules. The existing typed arena
reference contains one generated unsafe declaration. All 95 Rust tests
passed default debug and AVX-512 release; strict Clippy and the four audit
harness tests passed. The full default native audit and full Python runtime
suite did not finish within the subsequent combined execution budget; the
existing binary64 decoder bridge was not re-audited in the focused run.
No remote CI, complete historical rebuild, new performance benchmark, or
platform-independent machine-code proof is claimed.

## Next obligations

1. Extract the complete typed and bulk layout validators, or bind complete
   native traces to the proved `NativeTrace` predicate with a verified producer.
2. Prove typed inference, activity propagation, output admission, slot
   assignment and the actual schedule's backward dependencies.
3. Connect scalar forward/reverse AD and HVP to the existing reference
   contracts, with certified reached-operand rounding and domain checks.
