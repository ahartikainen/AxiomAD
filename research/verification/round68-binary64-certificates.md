# Round 68: concrete binary64 rounding certificates

The new opt-in `checked_scalar` and `verify_scalar_candidate` APIs implement
all nine arithmetic operations (neg, square, reciprocal, add, sub, mul, div,
sqrt and FMA). A hardware result is an untrusted candidate; the actual shared
Rust checker accepts only an independently certified finite word. Rust's
`f64` bit reinterpretation is the remaining representation boundary. The
ordinary V4 executor still uses the previous hardware arithmetic path.

## Native proof chain

- `NativeBinary64Scale`: exact scaled comparisons for arbitrary u128
  coefficients and u32 exponents, including alignment overflow.
- `NativeBinary64Cells`: finite word decoding, normal and subnormal midpoint
  cells, ties to even, rational and squared-root comparison.
- `NativeBinary64Arithmetic`: signed dyadic alignment and zero sign,
  product/quotient/sqrt, signed sum and fused single-rounding certificates.
- `NativeBinary64Dispatch`: the actual extracted raw-word operation dispatcher
  accepts only the corresponding exact integer specification.
- `NativeBinary64Rounding`: ordered binary64 magnitude lattice, adjacent
  midpoint identities, virtual overflow successor, rational decoder bridge,
  and globally nearest-even magnitude theorem.
- `NativeBinary64OperationRounding`: exact mathematical result magnitude for
  all nine raw-word operations in units of 2^-1074; actual dispatcher
  acceptance implies both the exact sign/domain certificate and the global
  nearest-even criterion. The sign of an underflowed zero is retained.

These six modules add 54 registered statements and 15 Rust bindings. Fresh
full native audit: 364 registrations, 97 bindings, 44 audited modules,
2,780 local declarations, no unexpected axioms. The four previously reported
Lean-generated unsafe constructor-index definitions remain; no new handwritten
unsafe proof definitions. The prior 310 contract fingerprints and 82 algorithm
bindings are preserved. No historical Mathlib/FloatSpec registry rebuild.

## Admission and completeness

The certificate is sound for every accepted finite word. It is not a total
software IEEE implementation. Nonfinite operands/results and invalid domains
are rejected; the virtual overflow successor is used to distinguish finite
rounding from overflow. Addition/subtraction/FMA may also reject otherwise
correct finite results when exact coefficient alignment cannot fit in u128.
No fall back to an uncertified value. The checked operation API is separate
from the default V4 executor; primitive soundness does not discharge complete
caller, jet, derivative error, schedule or whole-operation L4 obligations.

## Validation

117 Rust tests and strict all-target/all-feature Clippy passed. The independent
Python rational oracle compares binary64 candidates to exact adjacent-float
midpoints, using squared comparisons for sqrt and a single exact product plus
addend for FMA. 154,818 challenges (seed 68, 3,000 random cases per operation
plus boundary combinations and neighboring wrong candidates) produced zero
false acceptances and zero unexpected outcomes. All sampled valid candidates
for neg/square/reciprocal/mul/div/sqrt were accepted. Addition rejected 3,212,
subtraction 3,210 and FMA 2,701 otherwise correct candidates; these are
conservative alignment rejections, not incorrect rounding. The oracle script
and Rust line-oriented probe are reproducible parts of this change.

Three mutation challenges are registered for wrong tie parity, wrong root
midpoint scale and wrong FMA addend scale. See the accompanying validation
archive for actual challenge results. No remote CI, release provenance,
AVX-512, Python runtime binding or performance benchmark was run. No whole
scalar operation group has been promoted to L4. The next required scope is
certificate-backed primitive use in the actual V4 value/gradient/HVP path,
then exact-real error propagation and complete executor correspondence.
