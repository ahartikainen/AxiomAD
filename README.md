# AxiomAD

**Structure-first mathematical compilation and automatic differentiation.**

AxiomAD is a Lean-first research project for a future language-independent,
precompiled Rust differentiation runtime. Its goal is to discover a cheaper
mathematical representation of a program and its derivatives, rather than
blindly differentiating the original representation.

The original executable Lean core (GraphAtlas and generalized elimination)
operates over exact commutative rings, including `Int` and `Rat`. Native Rust
research has since expanded substantially; the experimental public crate is
not yet a released Rust/Python package or a general Stan/PyMC importer.

<!-- verification-progress:begin -->
## Verification progress — whole library

[![AxiomAD whole-library verification atlas: 25 scoped L4 paths; 1341 open closure tasks](docs/verification-progress.svg)](docs/verification-progress.html)

**25 registered scoped L4 paths** · 39 reference maturity groups · 169 operation labels · 1,341 open closure obligations. **Whole-library L4 remains open.** Latest reviewed batch: [run 49525613790](https://github.com/ahartikainen/AxiomAD/actions/runs/49525613790).

[Interactive offline dashboard](docs/verification-progress.html) (download the HTML and open it in a browser). Each circle is an item in its own inventory; click to inspect the scope, dependencies, evidence and remaining work. Green means registered native L4 for that exact scope. Other colors represent registered L0–L3/L5–L6; grey means no item-level maturity assessment. Outlines indicate supporting evidence, not certification. Counts across overlapping inventories must not be added as a completion percentage.

Regenerate both views after registry changes or successful proof runs:

```sh
python scripts/update_verification_progress.py
# After a successful full proof-batch run (requires gh and the audited commit locally):
python scripts/update_verification_progress.py --record-run RUN_ID
python scripts/update_verification_progress.py --check
```

See the [dashboard maintenance notes](research/progress/README.md) for scope reconciliation and the evidence policy.
<!-- verification-progress:end -->

## Product target and development agents

See the [product specification](docs/product-spec.md) for the intended end
product, mathematical contracts and release gates. Local development agents
should read [AGENTS.md](AGENTS.md) and use the [task guide](research/agents/README.md).

## Unified Rust API (rounds 102–107)

The new [`axiomad` crate](research/runtime/axiomad/README.md) provides one
shape-checked graph builder, reusable execution plans and workspaces over the
existing V3 and V4 backends. It supports explicit fast, checked, integer-checked
and certified policies within the underlying backend capabilities. The
[generated operation registry](research/runtime/axiomad/operation-registry.csv)
tracks implementation availability separately from formal maturity. The facade
and the new scalar/vector JVP, VJP, Jacobian and scalar Hessian paths are
tested, not newly formally verified. Existing theorem fingerprints and
proof sources are unchanged; native caller/source inventories were updated.

```sh
cargo test --locked --offline --manifest-path research/runtime/axiomad/Cargo.toml
cargo run --locked --offline --manifest-path research/runtime/axiomad/Cargo.toml --example basic
```

## Structured native research (round 11)

In addition to the dependency-free exact core below, the Mathlib research
compiler and native Rust V2/V3 prototypes now support structured matrix
execution and mixed-mode differentiation. The new V3 runtime retains dense,
diagonal, CSR, low-rank and Kronecker operators; automatic algebraic recognition
is opt-in. These are experimental research interfaces, not a released Stan
translator or formally verified native machine implementation.

See the [development roadmap](ROADMAP.md), [status](STATUS.md),
[verification ledger](VERIFICATION.md), [architecture](ARCHITECTURE.md),
[design decisions](DECISIONS.md), [benchmarks](BENCHMARKS.md),
and [V3 wire specification](docs/structured-ir.md).

## Quick start

Prerequisites: Lean/Lake via elan (the toolchain is pinned to 4.36.0), a native
C toolchain supported by Lean, and Python 3 for the optional CI scripts. No
Mathlib or third-party Lake package is required for the current milestone.

```sh
lake --no-cache --wfail build
lake exe axiomad-tests
lake env lean Audit.lean
lake exe axiomad-demo
lake exe axiomad-bench 1000 50
lake exe axiomad-structure-bench 32 100
lake exe axiomad-atlas 2 5 1000000 atlas.json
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

## Structure-first optimization and GraphAtlas

```lean
let .ok plan := GraphSearch.optimize graph | throw (IO.userError "invalid graph")
let .ok (values, gradient) := plan.prepare.valueAndVjp inputs weights
  | throw (IO.userError "evaluation failed")
```

`GraphSearch.optimize` discovers equivalent graph families, including shared
sums plus residual corrections, scaled common factors, balanced sums, prefix
sums and Horner-style factorization. It can optionally use a precomputed atlas
for bounded subgraph replacements. Every selected alternative carries a
polynomial equivalence certificate and a checked non-regression cost bound.
The new checker operates on the SSA graph, not its expanded expression tree.
If its budget is exceeded, the original valid graph is used instead.

`EliminationPlan.plan` searches arbitrary derivative-elimination orders;
`PreparedGraph.sparseJacobian` computes sparse rows from the shared array trace.
For one seed, existing matrix-free JVP/VJP routines are still the default.
See [GraphAtlas documentation](docs/graph-atlas.md) for APIs, proofs, the
archive format, the offline workflow and the explicit limits of the approach.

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
| `HigherOrder` | Matrix-free weighted Hessian-vector products via the existing reverse sweep over dual numbers |
| `Structure` | Proven degree bound, model classification, exact pairwise moment reformulation |
| `Plan` | Compare original and rewritten graphs and check the selected candidate |
| `Portable` | Versioned JSON bytecode, validation before execution |
| `Dual`, `Polynomial`, `Certificate` | Graph-native exact equivalence and first-order jet certificates |
| `Elimination`, `EliminationPlan` | Verified arbitrary-order sparse differentiation and bounded order search |
| `GraphEdit`, `Families` | Graph cuts, shared factors, residuals, prefix sums and balanced reductions |
| `Atlas`, `Search` | Offline circuit enumeration, Pareto lookup and checked beam optimization |

## Second-order API (unreleased)

For a prepared exact polynomial graph `p`, `p.valueGradHvp x v` returns
`(value, directionalValue, gradient, hvp)` for a single output. For fixed
output weights `w`, `p.valueVjpHvp x v w` returns the arrays of output values
and output directional derivatives, followed by the gradient and HVP of the
weighted scalar objective. Input and seed sizes are checked. Neither API
forms a Hessian matrix or constructs a symbolic gradient; both call the
existing array VJP with dual-valued inputs and zero-tangent seeds. These
APIs do not introduce a floating-point backend or a Mathlib dependency.

## Verification

The v0.2.0 Linux x86-64 build completed all 88 Lake jobs with warnings as
errors. The native regression suite passed 200 generated two-output models
across four execution plans, with exact oracles and separate rational,
malformed-graph, elimination, family and atlas tests. The public audit checked
157 theorems; the whole-module audit inspected 2,016 declarations (815 theorem
declarations). Both reported zero unexpected axioms. See [verification](docs/verification.md)
for theorem statements, coverage and limitations.

## Documentation

- [Architecture and mathematical foundations](docs/architecture.md)
- [Verification scope and trust boundaries](docs/verification.md)
- [GraphAtlas and generalized elimination](docs/graph-atlas.md)
- [Portable bytecode](docs/portable-format.md)
- [Performance and benchmark design](docs/performance.md)
- [Research and development roadmap](docs/roadmap.md)
- [Contribution and verification workflow](CONTRIBUTING.md)
- [Unified mathematical compiler research](research/mathlib/unified-compiler.md)
- [Experimental portable V2 runtime and Stan study](research/runtime/README.md)

## CI and release policy

Linux proof/runtime CI is automatic on every push and pull request. The
separate Mathlib proof workflow runs on relevant core, proof, test and
toolchain changes in pushes and pull requests, using the official precompiled
Mathlib cache. The manual
portability workflow checks Linux, Windows and macOS. Lean and the top-level
GitHub actions are pinned. The portability workflows have not been executed
in the initial authoring environment; only the Linux checks were run locally.
The manual atlas workflow generates independent archives for 1--4 inputs,
with bounded candidate counts, and uploads checked results and checksums.
The new hosted workflows have not been run as part of local validation.
No performance threshold based on noisy CI wall-clock time is enforced.

License: Apache-2.0. Project name and registry availability are not asserted.
