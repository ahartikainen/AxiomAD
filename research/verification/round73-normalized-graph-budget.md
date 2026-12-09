# Round 73: verifier-owned normalized scalar graph budget

Round 72 accepted only a separately supplied raw arithmetic program and exact
input prefix. Round 73 derives that program and its ordered result registers from
an independently supplied normalized scalar SSA tape. No Rust runtime code,
previous theorem contract, or existing L3/L4 promotion is changed.

## Proof chain

- `NativeScalarGraphReal.lean` integrates the supplemental round-72 exact-real
  tape proof. Induction over the typed chronological tape proves forward
  differentiation, reverse adjoint duality, coordinate gradients, and
  differentiation of the reverse sweep. Repeated operand indices accumulate
  contributions rather than overwrite them. The classical derivative claims
  use `domains`; the classical HVP theorem additionally uses an eventual
  neighborhood-domain premise.
- `NativeScalarGraphSymbolic.lean` instantiates the same generic local formula
  specification with symbolic expressions. Evaluation commutes with every
  sweep, including forward-over-reverse HVP. Zero contributions may be
  represented explicitly, so the resulting schedule is not asserted to equal
  the optimized Rust execution schedule.
- `NativeScalarGraphCompiler.lean` lowers the expressions to deterministic
  chronological rows, proves that every operand is in bounds and precedes its
  destination, and proves exact-real output agreement. Its input prefix is
  `[inputs, directions, binary64(+0), binary64(1), binary64(2)]`; comparisons
  bind raw words, not just decoded reals. The independent graph determines
  the exact rows and ordered `[value, directional derivative, gradient, HVP]`
  output registers. `certifyGraphBudget_spec` composes that proof with the
  round-72 verified raw trace and rational radius checker.

All registered roots and their local specification closures are locked.
The additions are full-only, preserving the existing V4-only audit scope.

## Scope and trust boundary

The tape is normalized scalar SSA with nine primitives (negation, square,
reciprocal, add, subtract, multiply, divide, square root, FMA). A `Fin` index
identifies every operand, including padding operands, and the requested output.
The formal checker receives the graph, inputs, direction and requested output
independently of the candidate. It rejects different code, prefix words or
ordered outputs, even if the submitted arithmetic trace is independently valid.
On acceptance its error radii bound the exact tape outputs; classical calculus
requires the separate domain premises above. Rejection, resource usage and
completeness of acceptance are not a guarantee of the numerical theorem.

This compiler deliberately expands expression trees without DAG sharing. It
is a reference specification and not a production V4 planner. It need not
execute the same schedule as native Rust, and it is not evidence that the actual
public AD graph was normalized correctly. The JSON adapter has small input/row
caps and separately supplied request and candidate files; parsing/I/O is not
part of the mathematical proof. It must not be used as a replacement for the
public API. The existing raw trace checker continues to enforce its own limits.

## Remaining shaped V4 L4 obligations

| Obligation | Result after this round |
|---|---|
| P1--P5 raw rounding, error propagation, margins and radius checker | Proved on acceptance (round 72) |
| P6 independent program generation | Proved for normalized reference tape; public graph-to-scalar and optimized schedule equivalence open |
| P7 input, literal, direction and seed binding | Reference prefix and fixed unit/zero seed semantics proved; public mapping open |
| P8 forward primal/tangent semantics | Exact normalized tape proved; native shaped trace correspondence open |
| P9 reverse adjoint semantics | Exact normalized tape proved; native shaped accumulation schedule correspondence open |
| P10 HVP semantics | Exact normalized tape proved under explicit calculus domain premises; native shaped trace correspondence open |
| P11 exported register mapping | Proved for reference compiler and raw trace; public runtime exports still to be linked |
| P12 end-to-end certified results | Reference tape acceptance bound proved; public Rust V4 end-to-end guarantee open |

No new shaped operation-group promotion: scalar L3 39/39; shaped scalar L4
0/39 under the existing strict promotion rule. The next step is a shared DAG
lowering with proven schedule equivalence, followed by public-to-prepared
scalarization and exact native output mapping. Do not equate reference-schedule
validity with proof of native caller control flow.

## Validation

Fresh extraction and strict Lean proof audit against the restored pinned
Lean 4.36/Mathlib/Aeneas/Charon toolchain: 57/57 modules; 476 registered
contracts (+56), 3,792 audited declarations and 2,429 theorem declarations.
All 420 previous contract fingerprints and 110 algorithm bindings match;
zero unexpected axioms. The Rust source scope is unchanged. The native tests
passed 122/122 and Clippy passed with all features and warnings denied.

With the proof build's module search path (`LEAN_PATH`) still available,
run `python scripts/check_native_graph_budget.py <output-directory>` using
Python 3.13+ (for `math.fma`). The 19 checked cases accepted all 13 valid
requests and rejected all six mutations. Four of the rejected candidates
had independently valid raw arithmetic traces, but the wrong program,
input prefix, direction or output order. All 78 exported output bounds and
all returned radius tables agreed with the independent exact-rational
fixture oracle. The formal modules are registered in the existing full CI
proof audit; the reference JSON fixture runner was exercised locally.
