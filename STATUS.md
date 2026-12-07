# Development status

Baseline: round 10, commit `791249d0628c5bbe5039c64e2554c0487d7b8f09`. Core v0.2.0 exact library remains compatible. Round 11 is the initial structured native V3 research increment. Status labels describe a bounded deliverable, not completion of the full roadmap phase.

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
