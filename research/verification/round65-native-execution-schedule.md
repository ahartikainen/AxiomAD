# Round 65: reverse lifetimes and adjoint initialization

The bulk planner now passes its normalized activity rows, arrival table and
read-kind table to the extracted complete reverse primal lifetime scan. The
actual evaluator calls the extracted initialization and scalar seed routines;
its source slice helper calls the extracted relative-range calculation.

## Native contracts

Four additional modules register 41 public theorems and nine Rust bindings:

- `NativeV4ReverseLifetimes.lean`: exact two-read update, step and entire
  scan. For admitted normalized rows the result is the pointwise maximum of
  initial lifetimes and all selected reverse read events. It is the least
  such safe retention table, and preserves every unread register's initial
  lifetime. The scan rejects invalid descriptor lengths, register counts or
  non-prior references, even in unreachable instructions. Scan order is
  ascending instead of descending because maximum retention is order
  independent; no numerical accumulation order has been changed.
- `NativeV4Initialization.lean`: actual generic fill and due-event loops
  terminate, reject invalid spans/cursors, and write exactly the cells of
  the processed prefix. The returned cursor stops at the first future
  entry (or end); on rejection a processed prefix may already have been
  written. For a sorted valid table, every remaining event at or before
  the requested event is processed. Untouched cells preserve their original
  values. The proof is polymorphic over the supplied Copy value; it does
  not prove floating-point zero conversion.
- `NativeV4InitPlan.lean`: exact entry-to-event projection and whole-table
  construction; chronological order and bounds follow from the admitted
  allocation certificate. Every present logical requirement produces its
  exact initialization entry, and no extra entry is invented. The actual
  scalar seed routine writes the supplied value to precisely the singleton
  output span (or does nothing for an absent span); invalid spans reject.
- `NativeV4ExecutionSchedule.lean`: the actual relative-range helper is
  correct for nonempty, bounded, disjoint source/destination spans. Its
  returned endpoints refer to the same absolute source cells. Composition
  retains forward/output and selected reverse reads through the final
  logical requirements. Initialization of an admitted plan succeeds, and
  successive cursor batches preserve cells of previously initialized
  allocations that are still live. The lifetime/slot theorems explicitly
  retain premises for the supplied normalized schedule, admitted layout,
  birth events and earlier cursor. They do not prove the entire executor
  control flow or its slice splitting, score accesses and arithmetic.

The full fresh audit passed 260 registered native statements, 65 Rust
bindings, 31 modules and 2,033 local declarations. All 219 earlier contract
fingerprints and 56 algorithm bindings were preserved; no unexpected axioms.
Four previously reported Lean-generated unsafe constructor indices remain;
none is a handwritten definition in the new proof modules. The ordinary and
FloatSpec registries and whole-operation maturity levels are unchanged.

## Runtime changes and cost

The temporary per-operation read batch is replaced by a linear read-kind
array, discarded after preparation. The initialization table now projects
already admitted chronological entries rather than independently sorting
another list. The generic initialization loop checks each span, and seeding
checks the singleton width; failure propagates instead of publishing a
rejected evaluation. Same-event entries can be reordered by the admitted
certificate because their inclusive lifetimes imply disjoint spans.
`source_range` calculates relative endpoints without an extra validity
branch; callers must supply the admitted bounds and disjointness. Preparation
and evaluation overhead have not been benchmarked.

Independent regression oracles exercise normalized reverse read policies,
repeated reads, invalid rows, due initialization prefixes with invalid spans
and cursors, scalar seeds, chronological reuse, and relative source ranges.
Four new mutation definitions challenge omitted second reads, initialization
from the wrong endpoint, same-event initialization omission and incorrect
relative source endpoints. Actual test/mutation outcomes are recorded in the
validation archive.

## Remaining proof boundary

- Exact public operation/shape-to-descriptor, read-policy, and birth/seed
  projection, including score-arena requirements and caller enforcement.
- Every actual forward/reverse/gradient-export access and its event order;
  full scratch/score/scalar arena correspondence and slice splitting.
- Ordered adjoint accumulation, repeated operands, primitive IEEE arithmetic,
  first- and second-order AD, structured numerical kernels and certified
  special functions; SIMD/mixed precision and compiler/FFI correspondence.
- Allocator search termination, completeness and resource usage, separate
  from the verified acceptance checker. No whole-operation L4 promotion.

The audit report describes the audited working tree; compare its source
snapshots and scope hashes against the delivered commit. A source refinement
proof is not a proof of compiler correctness or a release binary attestation.
