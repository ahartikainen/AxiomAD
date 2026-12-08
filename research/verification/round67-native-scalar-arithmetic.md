# Round 67: native scalar arithmetic and the concrete binary64 boundary

## Scope and evidence

The shaped V4 executor has callable binary64 value/gradient/HVP paths for all
nine scalar arithmetic groups. Add/subtract/multiply use the existing typed
operations; negation, square, reciprocal, square root, two-coordinate division
and three-coordinate FMA use the existing special-function score interface.
These are finite-domain paths, not a complete set of scalar overloads, mixed
precision or Stan lowering. Reciprocal/division reject zero denominators;
square-root derivative execution requires strictly positive finite input.
Local nonfinite results are rejected. FMA calls Rust `mul_add`, while its
score and Hessian model derivatives of the underlying exact-real expression,
not derivatives of the rounded machine function.

The actual Rust implementations now share extractable kernels:

- `NativeV4ScalarFormula.lean`: six lane opcodes and unknown-opcode rejection;
  directional add, subtract, multiply, divide and negate; ordered local value,
  slope and curvature formulas for square, reciprocal, sqrt and division;
  the FMA primitive call. All generic method correspondence premises remain
  explicit. No exact-real algebra or floating-point reassociation is assumed.
- `NativeNegateWord.lean`: actual checked integer sign transformation, bounds,
  involution and preservation of the magnitude word, universally over u64.
- `NativeBinary64Negation.lean`: exponent/fraction preservation, sign toggle,
  finite exact-rational negation and nonfinite classification; the final
  theorem connects the decoded result directly to the extracted Rust function.
  The Rust f64 bit reinterpretation boundary is trusted, not separately extracted.

The new modules add 21 registrations and 12 Rust bindings. Fresh audit:
310 registrations, 82 bindings, 38 modules, 2,428 local declarations, zero
unexpected axioms. All 289 previous fingerprints and 70 previous bindings
are preserved. Four existing Lean-generated unsafe definitions remain; no
new handwritten unsafe proof definitions. The historical mathematical and
FloatSpec registries (2,327 and 77) were not independently rebuilt.

## Concrete IEEE blocker

A minimal Rust probe containing f64 add, subtract, multiply, divide, sqrt
and mul_add was compiled by the pinned Charon extraction tool. The pinned
Aeneas translator failed with `Invalid inputs for binop` in
`interp/InterpExpressions.ml` (exit 2). The probe and actual logs are in
this round's evidence archive. This is a limitation of the tested toolchain,
not evidence that concrete arithmetic is impossible to verify by other means.
The conditional generic proofs do not establish that the real f64/f32 trait
instances satisfy an IEEE rounding relation. No axioms or exemptions were
introduced to hide this gap.

## Required work to complete scalar L4

1. Establish an independently specified and proved concrete IEEE primitive
   boundary, including signed zeros, subnormals, round-to-nearest ties-to-even,
   overflow, and exceptional input/output rules. Evaluate an integer/bit-word
   implementation or a verified certificate checker against the pinned
   FloatSpec model; retain fast hardware arithmetic only with a justified
   implementation correspondence or explicitly declared trusted boundary.
2. Prove binary64 representations of constants, domain checks, and actual
   primitive instance correspondence (including sqrt and true fused rounding).
3. Connect the ordered local formulas to exact-real value/derivative/Hessian
   semantics and derive explicit rounding-error bounds on the admitted domain.
4. Verify actual public operation-to-descriptor dispatch, including all scalar
   score paths and width/activity admission; prove the actual evaluator uses
   these routines in the scheduled order, with all accesses live.
5. Compose forward values, reverse accumulation and HVP export through the
   existing arena, initialization, retention and accumulation contracts.
   Cover repeated operands, shared subexpressions, disconnected inputs and
   nonfinite-result rejection. State error bounds for the complete admitted
   computation, not only isolated operations.
6. Run fresh audit and mutation tests with locked specifications. Promote only
   groups for which all scoped L4 obligations are discharged. Optimized SIMD,
   other precision and release/benchmark claims are separate scopes.

No whole group is promoted to L4. The per-group `native_l4` maturity records
explicitly retain the unresolved obligations. The reviewed 167-label coverage
now has 18 available, 7 composed, 50 bounded, 67 building-block-only and 25
missing-dedicated labels; 92 need additional implementation/integration.

## Validation and limitations

115 Rust regression tests, strict all-features/all-targets Clippy, 20 integrity
policy tests, two inventory tests and eight floating trace harness tests passed.
The new tests exercise analytic gradients/HVPs, both reuse modes for the new
operations, exceptional-domain rejection and recovery, a fused-vs-unfused
rounding distinction, and 200,018 sampled sign words. These tests are not
universal floating-point proofs. Six new mutation challenges are registered;
see the evidence archive for their actual outcomes. The new shared formulas
can affect rounding order and performance; no new performance benchmark,
AVX-512 release run, Python runtime test, remote CI run or release provenance
was produced. The proof audit records source snapshots and hashes, not a
verified compiler or distributed binary.
