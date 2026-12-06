# AxiomAD

**Structure-first mathematical compilation and automatic differentiation.**

AxiomAD is a Lean-first research project for a future language-independent,
precompiled Rust differentiation runtime. Its goal is to discover a cheaper
mathematical representation of a program and its derivatives, rather than
blindly differentiating the original representation.

Status: **0.1.0, exact scalar foundation**. This is an executable Lean library,
not yet a Rust/Python package or a Stan/PyMC importer. The current supported
language is integer literals, inputs, addition, multiplication, and negation.
The algorithms operate over exact commutative rings, including `Int` and `Rat`.

## Quick start

Prerequisites: Lean/Lake via elan (the toolchain is pinned to 4.36.0), a native
C toolchain supported by Lean, and Python 3 for the optional CI scripts. No
Mathlib or third-party Lake package is required for this first milestone.

```sh
lake --no-cache --wfail build
lake exe axiomad-tests
lake env lean Audit.lean
lake exe axiomad-demo
lake exe axiomad-bench 1000 50
```

Run the same validation as CI:

```sh
python scripts/check.py
```

An independently installed Lean 4.36.0 toolchain can run these commands without
network access. No external dependencies need fetching.

## Example

```lean
import AxiomAD
open AxiomAD

def main : IO Unit := do
  let x := Expr.input 0
  let y := Expr.input 1
  let f := Expr.add (.mul x x) (.mul x y)
  let .ok plan := compileBest 2 [f]
    | throw (IO.userError "Compilation failed")
  let .ok (value, gradient) := plan.prepare.valueAndGrad (#[2, 3] : Array Int)
    | throw (IO.userError "Evaluation failed")
  IO.println s!"value={value}, gradient={gradient}"
-- value=10, gradient=#[7, 2]
```

`compileBest` compares the original and algebraically rewritten shared graphs
using a simple instruction-count cost. The selected graph is checked against
its source and rewrites preserve its exact semantics and first-order jet.
`prepare` validates graph bounds once; repeated calls need no native compiler.

For vector outputs use `valueAndJvp inputs direction` or `valueAndVjp inputs
outputWeights`. The latter computes the weighted pullback, not a dense
Jacobian. Nested symbolic derivatives and the Taylor reference can already
produce higher-order quantities; a production higher-order planner is future
work.

## Principles

1. Structure first: detect dependencies, degree, shared subexpressions and
   reusable mathematical families.
2. Lift to a sparse dependency graph; preserve structure rather than materialize
   dense derivative matrices.
3. Unify differentiation through elemental linear rows, composition and
   transposition. Forward and reverse sweeps are different applications of
   the same linearized graph.
4. Discover alternative representations by exact rewriting and factorization;
   select by a cost model rather than blindly rewriting.
5. Optimize all requested outputs in one shared graph. Reuse computations when
   beneficial and distinguish model preparation from repeated execution.
6. Use Lean theorems and a checked execution plan as the contract for future
   backends. Numerical floating-point equivalence is a separate obligation.

## What works today

| Module | Responsibility |
| --- | --- |
| `Expr` | Exact expression semantics, directional AD, dependency analysis |
| `Rewrite` | Constant folding, factoring, cancellation, specialization; value and jet proofs |
| `Linear` | Sparse rows, coalescing, pruning, substitution and verified reverse elimination |
| `Graph` | Lifted register programs, symbolic semantics, SSA validation and source checker |
| `Compiler` | Hash-consed multi-output graph construction |
| `Dense` | Array-backed primal trace and reverse scatter with refinement proofs |
| `Runtime` | Prepared execution, value/JVP/VJP/gradient, end-to-end workspace theorems |
| `Taylor` | Independent polynomial coefficient evaluator and first-order correctness |
| `Structure` | Proven degree bound, model classification, exact pairwise moment reformulation |
| `Plan` | Compare original and rewritten graphs and check the selected candidate |
| `Portable` | Versioned JSON bytecode, validation before execution |

## Verification

The initial Linux x86-64 build completed all 50 Lake jobs with warnings as
errors. The native regression suite passed 200 generated two-output models
across three execution plans, including exact Int/Rat oracles and rejection of
malformed graphs. The public theorem audit and whole-module kernel audit
reported zero unexpected axioms. See [verification](docs/verification.md)
for theorem statements, coverage and limitations.

## Documentation

- [Architecture and mathematical foundations](docs/architecture.md)
- [Verification scope and trust boundaries](docs/verification.md)
- [Portable bytecode](docs/portable-format.md)
- [Performance and benchmark design](docs/performance.md)
- [Research and development roadmap](docs/roadmap.md)
- [Contribution and verification workflow](CONTRIBUTING.md)

## CI and release policy

Linux proof/runtime CI is automatic on every push and pull request. The manual
portability workflow checks Linux, Windows and macOS. Lean and the top-level
GitHub actions are pinned. The portability workflows have not been executed
in the initial authoring environment; only the Linux checks were run locally.
No performance threshold based on noisy CI wall-clock time is enforced.

License: Apache-2.0. Project name and registry availability are not asserted.
