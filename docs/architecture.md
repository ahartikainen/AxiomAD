# Architecture

## North star

The intended final system is a portable mathematical compiler, not a single AD
mode. The initial Lean implementation defines the semantic contracts first;
Rust, FFI and frontend adapters will refine these contracts later.

```mermaid
flowchart TD
  A[Model expressions / future frontends] --> B[Mathematical IR]
  B --> C[Dependency and degree analysis]
  B --> D[Exact rewrite alternatives]
  C --> E[Multi-output shared DAG]
  D --> E
  E --> F[Cost-based candidate selection]
  F --> G[Semantic certificate checker]
  G --> H[Validated register program]
  H --> I[Primal array evaluator]
  I --> J[Elemental derivative rows]
  J --> K[Forward application]
  J --> L[Reverse scatter / elimination]
  H --> M[Portable JSON]
  H -. future .-> N[Rust interpreter and specialized kernels]
```

## Lifted equations and linear operators

For an acyclic program with intermediate variables z, write

    z = F(x,z),  y = G(x,z).

Its linearization satisfies `(I-F_z) dz = F_x dx`. The triangular structure
means no matrix inverse needs to be materialized. Each `Instr` writes one
register; its `Local` derivative is a sparse row of coordinate/weight pairs.
`LinearPlan.forward` applies the local writes in order. `LinearPlan.reverse`
substitutes each written coordinate into the output row in reverse order and
coalesces repeated coordinates. The central theorem is

    Row.apply v (LinearPlan.reverse steps w)
      = Row.apply (LinearPlan.forward steps v) w.

This works even for repeated operands: `x*x` has two contributions to the same
coordinate. For the optimized array sweep the output adjoints are stored in a
one-dimensional workspace; the reverse operation clears the destination and
scatters scaled weights. No global derivative matrix is constructed.

## Exact structural analysis

`Expr.dependsOn` is conservative: absent dependency implies zero partial;
possible dependency does not imply nonzero. `Expr.degree` is an upper bound,
proven by an exact polynomial-in-one-variable representation. The family
classifier distinguishes constants, affine, quadratic and general polynomial
expressions. It is not complete for algebraically hidden cancellations.

The `Moments` module is the first mathematical reformulation case. It computes
`sum_{i<j}(x_i-x_j)^2` from count, sum and sum of squares in a single traversal.
Its equivalence theorem is exact over a commutative ring. The first release
exposes this algorithm explicitly; automatic recognition of an arbitrary
pairwise loop as this family remains a planned feature. A floating-point
implementation will use a stable centered form and separate error analysis.

## Sharing and optimization

An `Expr` is a tree reference language. The compiler interns `Op` values in a
single hash table shared by all roots. Inputs directly name register slots.
Identical operations with identical ordered operands share a register.
`Expr.optimize` folds integer constants and performs local zero/one,
cancellation, double negation and factoring rewrites, with explicit proofs for
values and first-order jets. The factored expression can introduce new shared
subexpressions; e.g., three `a_i*b+a_i*c` outputs reduce from nine operations
to four after factoring and CSE.

`compileBest` compares raw and optimized DAG instruction counts and selects
one certified candidate. This is a deliberately small, replaceable cost model;
no claim of globally minimal circuit or wall-clock performance is made.

The builder is treated as untrusted. `Graph.check` validates SSA and compares
its symbolically expanded outputs with the expected expressions. The theorem
establishes exact semantics for accepted graphs; the checker is not a scalable
final certificate format because expanded expressions can grow exponentially.

## Staging

- Source model: parse or construct expressions; optimize and compile once.
- Static data: `Expr.specialize` substitutes integer data and folds constants.
- Plan: validate and keep `PreparedGraph`; use precompiled Lean execution.
- Each evaluation: allocate workspaces, compute shared primal operations once,
  trace local derivative weights and sweep forward or reverse.

Dynamic branches, loops, implicit solvers and online checkpointing are not in
the v0.1 grammar. Their structured representations should extend rather than
replace the current semantics. The future runtime will reuse workspaces and
can specialize code without requiring recompilation of supported models.

## Future interface boundaries

Keep graph semantics, derivative contracts, optimization, bytecode, and
physical kernels separate. A model's mathematical representation must not
force its storage representation: sparse, dense, diagonal, low-rank and
matrix-free operators should all have the same application/transpose contract.
The future C ABI will use opaque prepared-program/context handles and explicit
buffer lengths and ownership rules. No Rust FFI or importer is implemented yet.
