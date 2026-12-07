# Round 33 proof contracts

The new modules use Lean 4.36.0 and the pinned Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

* `GammaPointConvergence`: the actual guarded round-32 point evaluator is
  sound and eventually accepts every positive width tolerance for exact
  rational nonpole input. Polygamma order must be positive. The automatic
  shift and finite `Nat.pair`/`Nat.unpair` search enumerate independent
  cutoff and arithmetic precision budgets. This is existence of a finite
  budget, not a practical complexity bound. Wide uncertain input intervals
  cannot necessarily be narrowed arbitrarily by increasing precision.
* `BetaInverseReference`: ports the integral-defined beta CDF, normalization
  and threshold facts; proves strict monotonicity on [0,1], existence and
  uniqueness of interior quantiles, continuity and first/second derivatives
  in probability for fixed positive shapes. No verified numerical comparator
  or inverse solver for this function in this increment.
* `NativeIntervalUnary`: sound accepted enclosures for seven unary
  operations on uncertain inputs. Exponential-based paths retain a +/-64
  endpoint guard and all paths retain order <=64. Log and reciprocal reject
  invalid interval domains. No universal rounding or completeness claim.
* `NativeGraphJets`: typed scalar expressions and real directional/mixed
  derivative proofs for arbitrary valid inputs and differentiable curves;
  sound interval forward-over-forward evaluation independent of the Rust
  reverse pass. Finite input indices are checked by the type. The reference
  can be inefficient or reject wide intervals; it is not the native DAG.
* `StructuredGraphReference`: scalarization of finite ordered sums, active
  matrix rows, gather and scatter with repeated indices, and triangular row
  substitution with active nonzero diagonal. Proves residual and first
  directional residual; mixed derivatives follow from the expression layer.
  Weighted-output checks apply to coordinate probes with the seed included
  in the base direction, not in the parameter/input probe. This covers
  differentiation of the seeded pullback, not a universal implementation
  proof of the Rust reverse sweep.
* `StructuredTraceFixture`: executable manually matched specifications for
  two diagnostic wires. It does not trust native derivatives or use them to
  select numerical intervals. It is not a verified parser, and the fixture
  shape/loop checks are ordinary executable code rather than an independently
  proved all-record admission theorem. The per-component checkers have the
  soundness theorems above.

## Reproduction

Compile dependencies in the ordered lists of `cases.json`, with the pinned
Mathlib package paths and compiled research module directory in `LEAN_PATH`.
Compile `StructuredTraceFixture` after `StructuredGraphReference`. All new
Lean files use the module system. Run `round33-gamma-fixtures.lean` and
`round33-unary-fixtures.lean` with the same environment. Generate actual
binary64 trace data with Rust:

```sh
(cd research/runtime/rust && cargo run --release --offline --example unary_certificate_trace) > unary-trace.csv
(cd research/runtime/rust && cargo run --release --offline --example structured_certificate_trace) > structured-trace.csv
python scripts/check_native_unary.py --interval unary-trace.csv
python scripts/check_structured_trace.py structured-trace.csv
```

The structured test has 24 full records (two graphs, three inputs, scalar,
auto, checkpoint block 1 and block 3) and three dedicated gradient records.
All actual output lanes, parameter and input gradient and mixed derivative
coordinates are checked for the full records. Dedicated first-order records
check the actual scalar value and parameter gradient; the fixture supplies
zero directions and synthetic zero JVP/HVP, not native HVP evidence.
The lower graph exercises all eight structured instruction variants. The
upper graph exercises repeated vector outputs and nonuniform changing seeds.
These are sample validations, not exhaustive instruction coverage. Auto
kernel is tested as selected by the native runtime; SIMD selection itself
is not established by this trace. The supplied tolerances (absolute 1e-12,
relative 1e-11) are deliberately conservative for graph diagnostics.
The unary checker uses absolute 1e-30 and relative 1e-12 as in round 32.
