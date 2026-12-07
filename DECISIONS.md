# Design decisions

- **Exact reference first.** Retain executable Lean semantics and proof audits; use independent Python rational/float references for native tests. Do not equate differential testing with Rust refinement.
- **Preserve structure at the wire boundary.** Version 3 is additive, retains V1/V2 compatibility paths and explicit factors rather than introducing mandatory model-specific code generation. Use vector register shapes and shared scalar coefficient DAGs for this initial subset.
- **Fixed/active is dependency-based.** Prepare only fixed data, never infer a permanent structure from a sampled parameter. Reprepare when fixed data changes.
- **Numerical policy explicit.** Default Ordered does not auto-reassociate. Reassociate is opt-in and may alter rounding, domain failures induced by overflow and other exceptional behavior; exact integer reconstruction is not an error certificate. Do not promise bitwise V2 compatibility. Future certified policy needs a verified numerical contract.
- **Bounded search and dense fallback.** Rank at most four and bounded integer Kronecker search in native V3, not complete algebraic structure discovery. Compare work/storage heuristic and check shape/resource limits. Keep valid dense fallback.
- **Keep benchmark scope honest.** Measure warm native mixed evaluation and preparation separately; compare equivalent requested outputs. Logical slots/coefficients are not RSS; no claims about Stan or other native libraries until measured.
- **Incremental compatibility.** Core dependency-free Lean API unchanged by round 11. CI retains Mathlib proof checks and adds structured native tests; no new Cargo dependencies. Benchmarks manually run. Future changes require scope and regression evidence.


## Round 12 decisions

- Compact contiguous row ranges represent explicit banded, triangular and
  rectangular block-diagonal matrix actions. These do not imply solver support.
- Preserve lane arithmetic order in SIMD; use runtime feature detection and
  keep scalar execution selectable. No FMA or parallel reduction substitution.
- Reusable workspaces borrow output buffers; the caller owns the workspace and
  may not retain a borrowed result across its next mutable use.
- Checkpointing retains guard execution and reports logical primal slots,
  not RSS. It trades recomputation and metadata for lower primal retention.
- Calibration is explicitly opt-in and uses one sample, not a proof over all
  inputs. The independent certificate gate checks actual result vectors and
  may reject both reassociated and ordered execution.
- MIR lowering accepts pinned stanc3 lowered forms, not arbitrary source
  semantics; normalization constants may be omitted only for direct additive
  likelihood contributions. Unsupported forms fail closed. Keep the older
  source-specific translator as an independent regression reference.

## Round 13 decisions

- Use direct indexed operators, not dense gather matrices. Repeated scatter
  indices accumulate; even dead invalid operations preserve domain guards.
- Store triangular coefficients packed by rows; use substitution and transpose
  substitution, not an explicit inverse. Reject singular pivots.
- Keep scalar candidate expansion bounded and ordered; reject unsupported
  solves rather than silently approximate. Calibration stays opt-in.
- Python binds a precompiled shared library through a small versioned C ABI
  with explicit ownership and shapes, no per-model native compilation or new
  Cargo dependencies. No stable packaging/API guarantee yet.
- Accept only supported stanc3 MIR forms. Fixed integer loops are bounded and
  unrolled; unsupported dynamic constructs remain rejected. Compare against
  Stan with an offset for parameter-independent constants and check parameter
  order, gradients and HVP before recording speed.

## Round 14: target semantics and derivative requests

Default general MIR lowering now retains full normalized targets. Legacy
callers that relied on a parameter-independent offset can explicitly request
`legacy`. `proportional` respects stanc's density-call mode and supported AD
annotations, not just an expression's numeric value. Stan 2.40 lognormal's
normalizing constant is retained in active proportional calls, matching its
actual implementation. `prepared-full` is explicitly selected: fixed folding
and hoisting can change binary64 rounding and require future certificates.
The portable generic runtime remains independent of target mode; the MIR
frontend emits the appropriate target program, with synthetic input `[1.]`.
Gradient-only execution has its own requested-output semantics; it must not
compute unused HVPs or require finite curvature to return a finite gradient.
