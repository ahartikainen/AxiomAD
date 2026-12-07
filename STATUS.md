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
