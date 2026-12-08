# Round 64: extracted reverse arrivals and adjoint endpoints

The bulk planner now calls `mark_arrival`, `reverse_arrivals`, and
`adjoint_ends` on the same logical descriptor and activity tables used for
forward preparation. `reverse_primal_reads` computes the read set for the four
normalized policies. Public `Op::primal_read_kind` is exhaustive: every added
variant must receive an explicit policy. The concrete enum projection and the
outer reverse primal-read scan have not yet been formally refined.

## Native contracts

Four new Lean modules register 38 public statements and seven Rust symbols:

- `NativeV4ReverseArrivals.lean`: checked optional-operand arrival, reverse
  step and entire descending loop. For arbitrary initial arrivals, each final
  arrival is the exact minimum of supplied seeds and active incoming edges
  from reached successors. An absent value means the candidate set is empty.
  The proof rejects invalid descriptor sizes, non-prior references (including
  unreachable rows), and register counts outside the resource limit. The
  processed suffix's reached states are preserved by every earlier step.
- `NativeV4AdjointEnds.lean`: complete endpoint scan, input gradient export,
  reached instruction's own reverse event and zero endpoint for absent
  noninputs. Input rows without arrivals are excluded later by the verified
  requirement constructor. For a reached reverse edge, the destination
  cotangent arrives by the contribution event and stays live strictly after
  it; the source cotangent is live at its own reverse event if its supplied
  seed events are at or before the forward/output event.
- `NativeV4ReverseReads.lean`: exact normalized primal read sets for cross
  derivatives, norm, softmax and no-primal-read operations. For an admitted
  descriptor every selected register is at most the destination register.
  Repeated operands need only one lifetime constraint, not deduplicated
  numerical contributions.
- `NativeV4ReverseBridge.lean`: compose admitted arrivals, endpoints,
  requirement construction and verified arena admission. At each active
  reverse edge the source and destination adjoints have distinct, live
  logical requirements; if the allocation checker succeeds their actual
  physical spans do not overlap. This is a contract for accepted schedules,
  not a proof of every access performed by the generic floating executor.

The native registry has 219 public statements and 56 Rust symbol bindings.
The ordinary and FloatSpec theorem registries and whole-operation maturity
levels are unchanged. The new mutation definitions target omitted second
operand propagation, zeroing a reached endpoint, and the wrong cross-operand
activity flag. A mutation is not considered detected until a fresh extraction
and its designated proof have actually failed.

## Regression and cost

The new tests compare the native reverse traversal with an independent
oldest-first fixed-point reachability and minimum-event oracle on every
small prior-reference graph through four registers, all input-prefix lengths,
all activity masks and output choices. The read-policy test checks every
selected register against an independent membership predicate.

Preparation now uses a separate reverse arrival scan, a complete endpoint scan
and the existing reverse primal-retention scan. The existing normalized activity
table lives until these scans finish; it is not retained in the execution plan.
No graph-sized additional permanent buffer is added. No numerical execution
kernel changes, but preparation-time overhead is not benchmarked.

## Outstanding work

- Exact projection from the public `Op` and inferred shape to descriptor,
  activity, primal read policy and initial birth/seed tables.
- Complete reverse primal-read retention caller, including score-arena reads.
- Construction and sorting of initialization events, actual zero-fill and
  output seeding, and accumulation in correct order (including repeated operands).
- Actual executor memory accesses and gradient export obeying admitted schedules.
- Scalar multi-arena validation, allocator search/resource behavior, native
  IEEE arithmetic, first-/second-order differentiation, structured numerical
  kernels, SIMD/mixed precision and compiler/FFI correspondence.

The audit and regression outcomes are recorded in the accompanying validation
archive; formal native source refinement does not imply verified compilation.
