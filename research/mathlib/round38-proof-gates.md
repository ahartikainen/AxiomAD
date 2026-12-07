# Round 38: proof gates for faster normal and linear kernels

This proof-only round builds on the Round 37 ordered-gradient optimization.
It adds three research modules, 41 registered theorems and nine executable
rational regression examples. It does not activate a new production rewrite.

## Weighted and centered normal compression (13 theorems)

For fixed data X, y, positive observation-specific scale factors tau, a
fixed coefficient anchor a, and active coefficients b and log-scale l,
define X' = X/tau rowwise, y' = (y-Xa)/tau and d = b-a. Then the residual
of (X', y', d) is exactly the original residual divided by tau. Its cached
Gram coefficients, residual polynomial, and score are consequently those
of weighted least squares with weights tau^(-2). The same cache works for
all b and l; the anchor need not be a least-squares solution and the
matrix need not be full rank. The normalized target is the shared-scale
normal target with original observation count and fixed offset
sum_i(log(tau_i) + c). The theorem requires positive tau; the algebraic
identities alone use Mathlib's totalized division and do not admit zero
standard deviations into a statistical model.

`target_jvp` transfers the proved directional derivative of the cached
target to the uncompressed weighted target. `beta_hvp_correct` and
`log_scale_hvp_correct` prove the derivatives of the uncompressed score
functions. With the direction fixed these are the two HVP blocks. These
identities hold at every differentiable parameter curve, not just at a
single fitted point. `weighted_target_cache_error` also transfers the
existing coefficient-approximation bound to a centered parameter box.
The bound concerns the exact residual polynomial of the represented cache;
formation/rounding of active centered coordinates, scale and offset errors,
and native factorized evaluation require separate bounds. The expanded
Gram polynomial is not a recommended stable production evaluator.

The algebra permits an empty observation set and rank-deficient matrices;
actual runtime and Stan overload/domain rules require independent admission.

## Ordered dot-product trace certificate (13 theorems, 9 examples)

`OrderedDotCertificate.audit` takes exact represented operand pairs,
a starting accumulator and a list of reported steps. Split steps report
a product and a total; fused steps report only a total. A step budget is
computed with exact rational arithmetic:

* split: |product - a*b| + |total - (previous + product)|;
* fused: |total - (previous + a*b)|.

The sum of these budgets bounds the last reported accumulator's error
relative to the exact dot product plus the initial accumulator. Missing or
extra trace steps are rejected. The acceptance function binds the reported
output to the final accumulator and checks the sum against the tolerance.
Negative tolerances are rejected. The cast theorem transfers the rational
sum to the exact real sum of represented operands; an initial accumulator
error is added rather than ignored. Two schedules on the same operand list
have disagreement at most the sum of their budgets.

This is an independently checkable **a posteriori** certificate, not a
universal proof that a processor implements IEEE 754. A valid certificate
can describe non-IEEE intermediate results and still bound the reported
output. Exact rational recomputation has overhead and is intended for
verification, not the hot loop. The operands and reported result must
be independently bound to actual model inputs and execution. Arbitrary
SIMD regrouping additionally requires an appropriate leaf-multiset or
index binding; the ordered checker does not verify that mapping itself.

## Fused normal numerical contracts (15 theorems)

The explicit Rust shared-scale normal kernel reuses a reported reciprocal,
then computes a residual, standardized residual, square, and optional mean
score. The new local product and square bounds use those actual reported
intermediates, not an assumed global rounding oracle. Direct division has
its own contract for the fallback path. The observation score is the
negative of the mean score. Reduction bounds sum all lane errors and
include the error of the actual reported reduction. Shared-scale score
bounds include the error of converting the observation count, and target
bounds include separate errors for log-scale and normalizer terms.

`shared_target_sound` and `shared_scale_sound` compose the per-lane and
reduction bounds. This gives a precise mathematical error certificate for
finite, bound traces with the stated scale and log/constant contracts. It
does not prove how libm computes log, how trace values were produced,
correct rounding of machine operations, domain guards, or native HVPs.
A reference trace can be checked using exact arithmetic or certified
outward bounds; computing all error bounds cheaply is a separate task.

## Validation and reproduction

Run against the pinned Lean and Mathlib installation:

```sh
lake build AxiomAD
python scripts/run_research_audit.py --mathlib "$MATHLIB_HOME" \
  --output /tmp/axiomad-round38-audit --case-filter round38 --jobs 1 --timeout 180
```

The runner rebuilds all three new modules plus their three historical
dependencies, with warnings as errors, audits every local declaration and
records theorem premises. Allowed foundational axioms are `propext`,
`Classical.choice`, and `Quot.sound` only. The full historical registry is
not claimed to have been rebuilt by this targeted run.

The local fresh audit passed all six cases (57 registered theorems: 41 new
and 16 dependencies). After removing unused derived instances from Step,
a separate fresh audit of the final dot module passed all 13 registered
statements again. The final sources account for 191 audited declarations
and 102 local theorem declarations across the six modules, with no
unexpected axioms. The sole generated unsafe declaration is Lean's
`Step.ctorIdx._impl` (constructor-tag implementation), not a handwritten
unsafe proof; the kernel proof axioms remain within the allowlist. All nine
rational examples compile, all 11 proof-harness tests pass, and all 32 Rust
tests pass. The original six-case report and the final one-case replacement
report retain their exact source snapshots and hashes.

## Remaining production gates

1. Bind actual optimized dot operands, output and trace records to the
   exact reference; verify scalar and SIMD index/order constraints.
2. Provide executable, inexpensive conservative bounds or a fallback for
   shared-normal arithmetic, including active data and signed zeros.
3. Certify the log/exp/normalizer implementations and the actual IEEE
   rounding semantics; FloatSpec's complete IEEE layer is still unverified.
4. Extend the centered cache gate to active coordinate-rounding, scale and
   offset errors, then verify production lowering and factorized cache
   evaluation, including all target modes and Jacobians.
5. Benchmark the enabled implementation against optimized Stan on matching
   value/gradient and HVP workloads. No new runtime or speed claim is made
   in this round.
