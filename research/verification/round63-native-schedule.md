# Round 63: extracted activity and lifetime scheduling

## Scope

Both V4 planners use the extracted `retain_reads` loop for logical read-event
updates. The bulk planner additionally builds one normalized `ActivityRow`
per register from the public operation's operands, and uses `propagate_activity`
and `forward_lifetimes` over that table. The forward scan checks prior references,
retains both operand reads at the destination event, and retains the output at
register-count event. The graph-wide activity recurrence leaves the input prefix
unchanged and computes the OR of the prior operand activity flags. Both scans
reject invalid lengths and indices. The native reverse planner uses the extracted
`first_arrival` minimum and batched read retention; its descending traversal,
reachability, seed setup and choice of reverse primal reads are not extracted.
Input-adjoint export retention uses `export_prefix`. `build_requirements`
constructs the exact logical requirement table consumed by the earlier verified
allocation checker.

## Proofs

Seven new modules contain 63 public theorem statements and 14 directly bound
Rust functions, in addition to internal helper/loop proofs:

- `NativeV4ReadEvents.lean`: single and batched read retention, exact least safe
  expiration, rejection of out-of-range references, and a chain of successful
  batch updates preserving all supplied reads.
- `NativeV4ActivityEvents.lean`: earliest adjoint arrival and operand activity.
- `NativeV4GraphActivity.lean`: exact graph-wide activity recurrence and uniqueness.
- `NativeV4ExportEvents.lean`: exact export prefix and unchanged noninput suffix.
- `NativeV4BuildRequirements.lean`: exact present and absent requirement rows,
  including invalid length/width/lifetime rejection.
- `NativeV4ForwardLifetimes.lean`: complete terminating forward scan, output
  retention, exact success conditions and least safe expiration.
- `NativeV4ScheduleBridge.lean`: compositional contracts connecting successful
  forward and reverse read batches, output/export events and built requirement
  rows to admitted, bounded and disjoint physical slots for simultaneously live
  distinct registers. These theorems have explicit premises for the supplied
  birth bounds, read batches, required rows and successful allocation admission.

All seven modules compiled on a fresh extracted Rust translation. The registry
now contains 181 public native statements and 49 Rust symbol bindings. Validation
results, including the complete audit status and preserved prior fingerprints,
are recorded in the accompanying validation archive. The ordinary and FloatSpec
research registries are unchanged. No promotion of whole-operation maturity.

## Independent regression checks

The new Rust schedule oracle tests exhaustively enumerate small normalized graphs
(17,287 activity cases, 172 accepted; 65,944 forward cases) and 6,924 small read
streams, comparing against independent dependency-mask and maximum-event oracles.
Other tests exercise invalid shapes, export bounds, requirements, and earliest
arrival. All 106 Rust debug tests and strict all-targets/all-features Clippy passed.
Mutation challenges for inverted activity, omitted second forward operand and
wrong requirement width are registered in the existing fresh-extraction harness.

## Cost and outstanding obligations

The new bulk graph descriptors and birth-option table use temporary O(register
count) preparation storage, and the planner makes additional linear scans. They
are not retained in the execution plan. The scalar and bulk reverse read batches
reuse small vectors (capacity five and two respectively); no graph-sized edge
stream is collected. No execution kernel is modified and no performance benchmark
establishes the overhead yet.

The remaining gap is exact correspondence of actual public operations and shape
analysis to normalized operand descriptors, initial births and activity flags,
complete descending reverse reachability and selection of primal read events,
output seed and actual gradient export/initialization, and actual executor
consumption of the admitted schedule. The scalar planner is only partially
refined. Allocator search/termination/resource guarantees, native IEEE arithmetic,
AD and HVP, special functions, SIMD/mixed precision and compiler/FFI correspondence
remain open. A verified checker certifies admitted layouts, not allocation
completeness. The source-to-binary provenance is not a machine-code proof.

The full native kernel audit passed all 181 registered contracts across 23
modules (1,491 local declarations, zero unexpected axioms). All 118 previous
contract fingerprints and 35 algorithm bindings are preserved. Three existing
Lean-generated unsafe constructor-index definitions remain explicitly recorded;
no new handwritten proof-module unsafe definitions are present.
