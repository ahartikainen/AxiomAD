# Round 69: certificate-backed shaped scalar workspace

`Plan::checked_workspace()` is an opt-in scalar-lane instance of the existing
V4 shaped `Evaluation`. It accepts prepared plans containing constants,
add/sub/mul/scale/sum and the neg/square/reciprocal/divide/sqrt/FMA scalar
special functions. Every reached primitive in these numerical paths proposes a
word and checks it with the Round 68 integer rounding certificate. Unsupported
operations fail admission. Rejected operands propagate absence; finite checks
reject absent results rather than returning an unchecked fallback. This path
uses binary64 input/constant words and supplies values, gradients and HVPs.
The ordinary and SIMD workspaces retain their previous numerical paths.

## Extracted contracts

- `NativeCertifiedWord`: finite literal admission, exact candidate gate,
  poison propagation, deterministic accepted-candidate model, arithmetic,
  square-root and fused trait refinement. The provider premise only requires
  that a candidate word is returned; the theorem does not assume that the
  hardware, libm or candidate algorithm is numerically correct.
- `NativeScalarLocal`: exact ordered value/gradient/curvature formulas for
  all nine opcodes, two/three-term ordered directional products, exact local
  directional score schedule, and composition with the checked word instance.
- `NativeCertifiedRounding`: a successful word from the actual extracted
  carrier satisfies the operation-specific sign/domain certificate and the
  global nearest-even magnitude criterion.

The local formulas evaluate real AD derivative formulas using individually
rounded arithmetic; they do not differentiate the discontinuous rounding
function. The local Hessian is represented by its six upper-triangle entries.
The checked special-function path requires a positive sqrt operand and rejects
any uncertifiable derivative coefficient, including inactive coefficients.
A correct result may be rejected on exponent-alignment gaps or overflow.

## Proof boundary

These proofs cover actual extracted generic arithmetic routines, not the
whole `CheckedDual`/`Evaluation` Rust wrapper. Rust `f64` bit reinterpretation,
candidate termination, public operation-to-descriptor conversion, complete
caller/dispatch/access correspondence and accumulated exact-real derivative
error remain outside the established end-to-end theorem. Prepared constants
are treated as supplied finite words; their provenance or prior optimization
and constant-folding transformations are not certified. Full operation-group
L4 is not claimed, and no maturity level is promoted.

## Regression validation

119 Rust tests, including both checked workspace tests, and strict all-target,
all-feature Clippy passed. Analytic value/gradient/HVP fixtures cover all nine
arithmetic groups, repeated operands, FMA cancellation, memory reuse modes,
domain rejection, conservative alignment rejection and workspace recovery.
No performance benchmark, AVX-512, release provenance, Python binding or
remote CI was run. See the accompanying validation archive for the native
kernel audit, preserved contract locks, and mutation results.

Fresh full native audit: 379 registered contracts (+15), 103 Rust bindings
(+6), 47 audited modules, 2,933 local declarations, no unexpected axioms.
All 364 previous contract fingerprints and 97 algorithm bindings are preserved.
Four previously reported Lean-generated unsafe constructor-index definitions
remain. The three new focused fresh-extraction mutation challenges passed:
inverted certificate gate, missing mixed curvature, incorrect directional
cross term. The historical Mathlib/FloatSpec registries were not rebuilt.
