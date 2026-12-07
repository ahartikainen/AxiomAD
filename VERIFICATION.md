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

Exact-real algebra and derivative correctness do not guarantee binary64 equivalence. Python V2 fixed staging may use exact rationals; Rust stages in binary64. `Ordered` suppresses automatic restructuring, not all differences from another implementation. `Reassociate` certifies equality of selected integer factors to the prepared coefficient matrix in checked integer arithmetic; it does not certify the evaluation error of those factors. Floating-point counterexample: row of threes, inputs [1e16, 1, -1e16, 0, ...] gives 4 in ordered mode and 0 in factorized mode, versus exact 3. Native interval endpoints, IEEE proof, and robust numerical kernels are open. Previous conditional interval theorems remain useful but do not establish native certificates.

## Gate for new operators

Specify shapes/domains; implement exact semantics; prove forward and adjoint actions and differentiated actions when supported; test export and malformed input; compare native output to independent reference including negative cases; assess rounding and overflow; benchmark equal workloads. Document unsupported forms and reject them, rather than silently approximate. Keep dependency versions and proof source hashes in reports.
