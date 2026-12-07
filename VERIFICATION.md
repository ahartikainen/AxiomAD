# Verification ledger

## Evidence tiers

1. Mathematical identity (stated assumptions and domain).
2. Executable Lean algorithm with checked equivalence, AD or certificate theorem; strict warnings and allowed foundational axioms audited by `scripts/run_mathlib_research.py`.
3. Exported wire fixture checked against the Lean reference; native differential, regression and malformed-input tests.
4. Formal machine implementation refinement, including parser, indexing, storage, IEEE arithmetic and special-function behavior. This tier remains open for Rust V2/V3.

Never report tier 3 as tier 4. Keep mathematical scope in `research/mathlib/cases.json` and source audits. The exact core is tested separately by `scripts/check.py`. Mathlib CI checks all registered cases by default, with selected case runs available manually; it uses the pinned official cache. Native CI compiles and tests both wire runtimes offline and checks the exported fixture. Diagnostic benchmarks are manually triggered, not flaky pass/fail timing thresholds.

## Round 11 contracts

- `StructuredWire.lean`: row storage/action, transpose, low-rank and Kronecker contractions, flattening, typed fixed-operator lowering, semantic preservation for certified fixed plans, register depth and emission accounting (21 audited theorem statements).
- `StructuredAD.lean`: exact batched axis pairing, dual primal/tangent and shared input/coeff pullbacks, and classical differentiation of these actions along admissible curves (10 audited theorem statements).
- `structured.axd` and `structured-expected.json`: Lean-exported fixed matrix composition, four vectors checked against actual Lean output and Rust execution.
- Native generated tests: parameter sharing, both active factors, repeated reads, seed/input directions, malformed shapes and domains, empty widths, large compact operators, exact detection/fallback, changing fixed data, forward-only path.

## Numerical boundaries

Exact-real algebra and derivative correctness do not guarantee binary64 equivalence. Python V2 fixed staging may use exact rationals; Rust stages in binary64. `Ordered` suppresses automatic restructuring, not all differences from another implementation. `Reassociate` certifies equality of selected integer factors to the prepared coefficient matrix in checked integer arithmetic; it does not certify the evaluation error of those factors. Floating-point counterexample: row of threes, inputs [1e16, 1, -1e16, 0, ...] gives 4 in ordered mode and 0 in factorized mode, versus exact 3. Round 12 introduces an independent diagnostic interval acceptance gate for actual native output. Its exact bound is proved, but the enclosure implementation and Decimal endpoint contract are assumptions, not IEEE or machine-code verification. Robust certified native numerical kernels remain open.

## Gate for new operators

Specify shapes/domains; implement exact semantics; prove forward and adjoint actions and differentiated actions when supported; test export and malformed input; compare native output to independent reference including negative cases; assess rounding and overflow; benchmark equal workloads. Document unsupported forms and reject them, rather than silently approximate. Keep dependency versions and proof source hashes in reports.


## Round 12 contracts (34 newly audited statements)

- `StructuredBytecode.lean` (5): checked register reads and flattening of
  typed fixed-operator plans, retaining all prior registers as a suffix.
- `PackedRowsWire.lean` (9): contiguous row decoding and bounds; exact
  forward/transpose actions; clipped band and block offsets.
- `CoefficientBytecode.lean` (10): canonical integer fields, postfix token
  stack decoding and exact rational evaluation. The token fields are already
  split; no raw string lexer or binary64 conversion theorem is claimed.
- `StructuredReplay.lean` (7): generic checked block execution from a saved
  dependency frontier, preserving results and failures. The Rust liveness
  implementation is tested, not proved to refine this abstract schedule.
- `NativeIntervalGate.lean` (3): endpoint error radius and pointwise acceptance
  for every vector coordinate, assuming the enclosure contains the true result.
- Native regression: 120 new exact-rational comparisons for compact/batch
  operators, 80 MIR native/reference comparisons, AVX2 finite bitwise tests,
  warm allocation measurement, checkpoint replay, guard failures, adaptive
  mismatch rejection, numerical fallback and four model point certificates.

The full Rust parser, raw-text roundtrip, complete active/nonlinear lowering,
index/unsafe SIMD and IEEE refinement remain open. The Stan importer is tested
against independent analytic references and the older model-specific code;
it is not formally verified, and has not been compared against an executing
Stan runtime. It accepts a bounded subset of trusted compiler output only.

## Round 13 scope

- `IndexedOperators`: exact checked-index roundtrip, scatter accumulation,
  gather/transpose pairing, gather composition and broadcast pairing.
- `TriangularSubstitution`: exact recursive lower-triangular solve is a left
  and right inverse under nonzero diagonal hypotheses; uniqueness and quotient
  dual contracts. Rust's upper/lower implementations are differentially tested,
  not machine-refined by this proof.
- `StableBoundedTransform`: complementary sigmoid, its slope derivative,
  softplus derivative and real interval-transform log Jacobian.
- `TriangularResidual`: componentwise residual-error bound using the exact
  triangular recurrence. `solve_certificate.py` is an independent bounded
  rational checker; it does not certify derivatives or floating coefficient
  formation. No small-residual-only acceptance rule.
- New FFI requires valid, correctly sized nonaliasing caller buffers and
  exclusive valid handle ownership. The Python wrapper serializes calls on a
  handle. Catching panics and testing mutations do not prove memory safety or
  complete parser/native correspondence. ABI version is experimental.

Four new proof cases / 25 listed theorems pass; the combined 147-case registry
contains 553 statements. Complete combined CI has not yet been rerun locally.
