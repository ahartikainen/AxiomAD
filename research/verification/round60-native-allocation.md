# Round 60B: native allocation and activity contracts

The direct extraction now includes 25 shared Rust helpers. Five new helper
contracts and fourteen consequences/compositions are registered under
`NativeV4Allocation.lean`. They refer to freshly extracted definitions, not
separately written Rust models. Scalar V4 uses the activity, retention and
adjoint assignment helpers; bulk V4 uses the split, coalescing and retention
helpers in its existing planner. Explicit Option matches in three helpers are
retained to keep extraction simple (local Clippy allowances only).

The contracts prove exact nonempty prefix/remainder arithmetic, complete
admission and rejection conditions for spans, preservation and disjointness of
cell partitions, adjacency and bounds of coalesced spans, Boolean activity,
maximum last-use event, and dense active adjoint slots with resource rejection.
Two-step retention and consecutive slot assignment compose the extracted
functions. No proof of the free-list search, sorting, truncation, Vec mutation,
whole planner, or executor is implied. In particular a lexical call-site record
is not a proof of the runtime caller's control flow.

Fresh full extraction and audit: 11 modules, 675 local declarations, all 67
registered native contracts and zero unexpected axioms. The two unsafe
declarations in the reference closure are existing Lean-generated
`Op.ctorIdx._impl` and `Domain.ctorIdx._impl` definitions; the new module has
zero unsafe declarations.
The 48 old contract fingerprints are preserved. Ordinary research registries
are unchanged (296 cases, 2327 ordinary + 77 optional statements). Rust debug
97 tests and strict Clippy passed. Full historical research audit and optimized
execution refinement are not claimed. See the accompanying validation archive
for the precise additional test, mutation and provenance results.

## Remaining work in priority order

| Scope | Current status | Next proof obligation |
|---|---|---|
| Continuous verification | Local native gate and protected locks implemented | Remote CI, protected branch, independent reviewer, signed release attestation; extend to historical and optional proof families |
| Arena allocation | Exact native split/coalescer/retention contracts; conditional trace theorem | Extract complete free-list/Vec loops; prove sorted disjoint ranges, conservation, first-fit selection, lifetime reuse and trace production |
| Graph admission | Native SSA/index/category/activity guards | Complete typed instruction inference, graph validation and activity induction |
| Scheduling and adjoints | Event arithmetic, last-use and consecutive slot contracts | Prove complete schedule, actual operand reads, zero initialization and accumulation |
| IEEE and precision | Native classification/decoder bridge; reference rounding contracts | Native arithmetic, subnormals, exceptional values, FMA, error propagation, mixed precision |
| AD | Exact-real scalar/structured reverse, reference jets | Actual scalar forward/reverse, HVP and then bulk evaluator correspondence |
| Numerical providers | Scoped reference proofs and certificates; bounded native providers | Native certificate binding and error bounds, special functions, distributions, inverse functions |
| Optimization | Reference rewrites and reduction models | Actual graph transformation, SIMD, parallel execution, checkpointing |
| Public execution | Experimental runtime, wire and Stan lowering, tested FFI | Complete parser, importer, ABI, Python binding, integration and trusted compiler/hardware boundary |

No entire operation group is promoted to native refinement. The 39-group
maturity registry remains 4 L0, 4 L1, 4 L2 and 27 L3, none L4+. The 167-label
implementation inventory regenerated from its Round 58 reviewed mappings
remains 18 available, 8 composed, 47 bounded, 69 building blocks, 25 missing
dedicated. These counts are scoped census classifications, not formal native
coverage percentages. There are 94 labels with only building blocks or no
dedicated implementation. The next development batch should prove the actual
allocator/validator loops and then connect their event and storage invariants
to the typed native executor.
