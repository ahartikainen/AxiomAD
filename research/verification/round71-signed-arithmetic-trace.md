# Round 71: signed arithmetic and raw trace error propagation

## Scope

The new public `verify_arithmetic_trace(&[u64], &[ArithmeticTraceRow])`
checks the actual raw finite binary64 words, not trusted floating-point
values supplied by the candidate provider. A trace contains a nonempty
input prefix followed by exactly one result per row. Opcodes use the
existing `CheckedScalarOp` discriminants. Every operand index, including
unused padding, must precede the output index; a malformed row, a nonfinite
input, an uncertifiable candidate, or more than 1,000,000 words is rejected.
No claim is made about the provenance of the supplied input prefix or about
whether the rows implement a specific high-level AD graph.

## Proof chain

- `NativeNearestError.lean`: magnitude half-upper-ULP error bound and
  actual real-unit conversion, including subnormal results and binade
  boundaries; integrates the previous focused Round 70 proof.
- `NativeSignedError.lean`: connect the exact signed real operation to the
  operation-specific sign/domain certificate. The local error bound for
  every accepted word and the actual extracted certified arithmetic carrier
  does not require the candidate provider to round correctly.
- `NativeArithmeticTrace.lean`: total-correctness contracts for the row,
  input scan, row scan, and public admission function. An accepted trace
  has strictly prior operand references and a valid certificate for each row.
- `NativeTraceBudget.lean`: exact-real operation semantics and a posteriori
  perturbation bounds for all nine opcodes. Strong induction over the
  admitted straight-line trace gives bounds for all intermediate real
  targets. The separate domain theorem establishes nonzero exact
  denominators and positive exact square-root arguments.

The theorem `verify_arithmetic_trace_budget` combines the extracted public
checker with the independent radius recurrence. The recurrence takes
reported rounded words and earlier radii; no exact target is needed to
calculate those radii. Input radii are zero, since the supplied binary64
words are the reference inputs. Each subsequent radius is a half-upper-ULP
rounding allowance plus the operation's perturbation bound. Division and
reciprocal require a radius strictly smaller than the rounded denominator's
magnitude. Square root uses a conservative rational bound with a strictly
positive lower margin. These checks are premises of the current Lean
mathematical recurrence, not a new formally verified executable radius
checker. Correct traces can be rejected by the existing finite-word
certificate or by the conservative domain margins.

## Remaining L4 obligations

This is native raw arithmetic trace refinement, not complete shaped V4 AD
refinement. The public operation-to-prepared-plan conversion, the actual
value/gradient/HVP trace generation and binding to its input/output
registers, the bit reinterpretation boundary of the existing floating-point
workspace, and executable radius computation remain to be verified. In
particular an arbitrary valid arithmetic trace need not implement the
requested differentiation algorithm. No complete operation group is promoted
from L3. The default hardware and SIMD workspaces are unchanged.

## Regression evidence

All 121 Rust regression tests, strict all-target/all-feature Clippy, 20
integrity policy tests and 10 maturity/float-trace tests passed. Independent
validation generated 1,000 deterministic 12-row arithmetic DAGs using the
actual Rust trace checker, of which 455 were accepted. Exact-rational
interval propagation (including integer-root sqrt enclosures) checked 5,412
intermediate bounds with no failure or inconclusive comparison. The radius
margin checks completed 447 of the accepted traces; eight were withheld at
a failed domain margin. The independent Python recurrence is sampled
validation, not a formally verified executable checker. The harness and
accepted words are supplied in the validation archive.

No release-provenance rebuild, Python-binding regression, AVX-512 test,
performance benchmark, remote CI run or full historical Mathlib/FloatSpec
rebuild was performed.

Fresh full native audit: 399 registered contracts (+20), 107 direct Rust
bindings (+4), 51 modules and 3,211 local declarations, with zero unexpected
axioms. All 379 earlier fingerprints and 103 bindings preserved. Four
previously reported generated unsafe declarations remain; all four new
proof modules have none. The source scope contains 63 files.

Three focused mutation challenges passed after fresh Charon/Aeneas
extraction and generated Lean compilation, reusing unchanged prerequisite
proof objects: wrong third operand, inverted input-finiteness admission,
and checking an earlier output instead of the current row. Each produced
an error within its designated Lean theorem. The mutation runner now uses
the full dependency closure for full-only target modules.
