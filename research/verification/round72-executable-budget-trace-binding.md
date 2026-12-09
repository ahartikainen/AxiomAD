# Round 72: executable radii and fixed-program trace binding

## Scope and trust boundary

The new Rust `verify_bound_arithmetic_trace(expected, rows, indices, words,
outputs)` checks a candidate trace for an independently fixed arithmetic
program. The caller supplies `expected` (all exact input words), `rows`
(the program) and `indices` (the ordered result registers). The candidate
supplies `words` and `outputs`. The prefix and exported words are compared
bit-for-bit, including the signs of zero; row admission verifies the full
existing raw-word nearest-even certificate. A nonempty output index list
is required. Repeated output indices are supported. No operation, input,
constant, direction or output mapping may be chosen by the candidate.

This does **not** establish that the independently supplied program was
correctly compiled from the public shaped V4 AD graph. Neither the new raw
checker nor the exact-rational radius checker is silently inserted into the
existing `CheckedWorkspace` interface. The old hardware, SIMD and checked
workspaces retain their existing behavior and scope.

## Proof chain

- `NativeExecutableBudget.lean`: executable signed binary64 rational decoder
  and half-upper-ULP conversion; the rational perturbation formulas and
  nonzero/positive margin checks equal the mathematical recurrence from
  Round 71. `proposeRadii` builds a candidate radius array; `checkRadii`
  independently checks every entry by exact rational equality. Successful
  `computeRadii` establishes the recurrence, so the existing global theorem
  proves every register's error bound and the exact-real operand domains.
- `NativeTraceBinding.lean`: extracted Rust prefix and output scan loop
  contracts, including termination and bounds; the public binding gate
  composes those checks with the previously refined raw trace gate. The
  `certifyBoundBudget` executable Lean combination runs that extracted gate
  before calculating and checking radii. `programExact` depends only on the
  externally fixed input words and instruction list, never on candidate
  intermediates. `certifyBoundBudget_program_spec` bounds the actual bound
  result words against this independent exact-real program.
- `NativeLocalReal.lean`: instantiates the previously refined local formula
  kernel with exact real primitives. All nine value formulas match the raw
  operation semantics; Mathlib's classical `HasDerivAt` establishes the
  local gradient along arbitrary differentiable operand curves and the
  derivative of all three gradient coordinates using the six stored Hessian
  entries. Reciprocal/division require nonzero denominators, square-root
  derivatives require strictly positive inputs. This is a local calculus
  bridge, not yet a whole-graph native differentiation theorem.

Acceptance is sound, not complete. Finite-word rounding certificates can
conservatively reject add/sub/FMA with large exponent gaps; error propagation
can reject when a domain margin is insufficient. Rational numerators and
denominators can grow substantially. The current reference checker has no
rational bit-size budget or measured production performance. The theorem
uses exact rational arithmetic; it does not claim that arbitrary-precision
runtime code generation, JSON parsing, the external caller, or the Rust
floating-point bit reinterpretation boundary has itself been verified.

## Executing the checker

The standalone Lean JSON adapter can be run in the full native proof build
using the new optional `--budget-input` argument to
`scripts/run_native_refinement.py`. It expects a JSON array of requests with
`inputs`, `rows`, `indices`, `words`, and `outputs`. Each row is a four-item
integer array `[opcode, a, b, c]`. Opcodes are 0 neg, 1 square, 2 reciprocal,
3 add, 4 sub, 5 mul, 6 div, 7 sqrt, 8 fma. All words are integer binary64 bit
patterns, not decimal values; use an integer-preserving JSON reader. The
result is a JSON array of acceptance decisions and, for accepted requests,
radii in `[numerator, denominator]` decimal-string pairs. Output radii are
selected by the fixed `indices`. There is no unchecked fallback.

For example, after installing the pinned offline dependencies, run:

```sh
python scripts/run_native_refinement.py --mathlib /path/to/mathlib4 \
  --aeneas /path/to/aeneas --nightly /path/to/nightly \
  --output native-report --timeout 600 \
  --budget-input research/verification/fixtures/native-budget.json
python scripts/check_native_budget_fixture.py \
  research/verification/fixtures/native-budget.json native-report/budget-check.json
```

The fixture checks every opcode, repeated output indices, input substitution,
output substitution, a bad operand reference and failure of a derivative
arithmetic denominator margin. The independent Python `Fraction` oracle
compares all 12 radii of the accepted request exactly; it is a regression
oracle for these fixtures, not a proof of all trace acceptance decisions.
The adapter and fixture are also wired into the native CI audit.

## Remaining shaped V4 L4 obligations

The following scopes must not be conflated:

| Obligation | Result |
|---|---|
| P1--P5: rational decoding, local roundoff, perturbation formulas, margins, global executable radius checker | Proved on acceptance in Lean, composed with extracted Rust admission |
| P6: independently generate the exact raw arithmetic program from the actual public AD graph | Open |
| P7: bind graph inputs, literals, directions and seeds | Fixed raw input prefix proved; high-level mapping open |
| P8: forward primal/tangent semantics and native trace correspondence | Local classical derivatives proved; whole graph/runtime mapping open |
| P9: reverse adjoint semantics and ordered native trace correspondence | Earlier accumulation proofs plus local calculus; whole graph/runtime mapping open |
| P10: HVP semantics and native trace correspondence | Local Hessian calculus proved; whole graph/runtime mapping open |
| P11: bind exported value, gradient and HVP to certified trace registers | Fixed output-register binding proved; derivation of those registers from the public AD graph open |
| P12: end-to-end native value/gradient/HVP guarantee | Open |

A verified trace compiler/checker must supply its own program and ordered
output indices. Checking a program selected by the candidate would not prove
that the candidate differentiated the requested graph. A new compiler must
also establish scalarization of shaped operators and all public-to-prepared
instruction mappings, and preserve the established lifetime/arena and
rejection contracts. No operation-group L4 promotion is made this round.
