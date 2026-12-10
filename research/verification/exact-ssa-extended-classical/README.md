# Round 135: complete exact extended scalar SSA classical refinement

The public raw-word Rust entry point `exact_ssa_extended::exact_ssa_extended_ad`
now has a complete scoped L4 theorem:
`AxiomADResearch.NativeExactSsaExtendedClassical.classical_complete`.
The implementation and reviewed native extraction are unchanged.

The 42 locked theorem targets are split across three modules:

- `NativeExactSsaExtendedCurves` (10): relates the exact native value/tangent
  and each ordered derivative coefficient/directional coefficient to real
  differentiable operand curves, for all nine opcodes. Affine jets are
  transferred using the Frechet chain rule; negation and FMA use the locked
  decoded-word specifications. Operand bounds and mathematical domains
  follow from successful local admission.
- `NativeExactSsaExtendedGraphCurves` (11): propagates those relations across
  the complete chronological trace and descending shared reverse sweep,
  preserving ordered edge multiplicity, output dimensions and exact
  directional adjoint curves. No distinct-operand assumption is required.
- `NativeExactSsaExtendedClassical` (21): establishes a real neighbourhood
  of every accepted input on which the primitive domains remain valid;
  compares the independently evaluated graph under actual coordinate
  perturbation with the transpose recurrence; and transfers the derivative
  of the adjoint curve to the derivative of the classical partial. The
  final public theorem joins the earlier complete native admission and
  rejection policy with these classical derivative guarantees, without
  additional caller-supplied premises.

On acceptance the forward tape contains the exact real value and JVP at
all positions; each initial active input's reverse pair contains its
classical partial and directional derivative of that partial (HVP).
The last tape position is the scalar objective. Rejection is exactly the
ordered word-level policy, not failure of real differentiability alone.
The proof uses the real-domain neighbourhood, not a claim that adjacent
real or binary64 inputs would all pass exact numerical admission.

Reproduce using the existing extended exact arithmetic audit flags plus
`--ssa-extended-classical` (requires `--ssa-extended-calculus`, and thus
native admission, extraction, previous arithmetic/reduction and transpose
locks). The complete contract lock binds the relevant reviewed source
closures. All three modules pass the strict kernel audit; only the
permitted foundational axioms `propext`, `Classical.choice` and `Quot.sound`
are used. No new unsafe or partial declarations are present.

Scope: all-active scalar initial inputs, chronological add, sub, mul,
negation, square, reciprocal, division, FMA and square root, nonempty tape
of at most 1,048,576 positions. Exact intermediate admission is conservative;
all required ordered local jets, products and accumulations must admit.
This does not cover unrestricted rounded execution, allocator failure,
multiple independent outputs, inactive input APIs, shaped execution,
V3/V4 public lowering, SIMD or FFI. The integrated matrix-vector graph
with the extended operator set is not part of this theorem. The `typed-ssa`
whole-group L4 flag remains false.
