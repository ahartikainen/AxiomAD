# GraphAtlas and structure-first optimization (0.2.0)

## Guarantees and scope

The supported language remains integer literals, inputs, addition,
multiplication and negation. All optimization equivalences are **exact
commutative-ring identities**, including the formal first-order jet. No claim
about IEEE 754 equivalence or native Rust performance is made. A graph may be
dense in its global dependencies but retain a small structured representation.

The optimizer is intentionally separate from its mathematical checker:

1. `PolyGraph.signature` interprets a validated SSA graph in sparse multivariate
   polynomials, with sorted monomial variables and sorted/coalesced coefficient
   terms. It operates directly on a register array; it does not unfold the DAG.
2. `GraphEdit` and `Families` propose alternative graphs, including extra
   intermediate vertices. Proposals are untrusted.
3. `GraphAtlas` enumerates restricted scalar SSA circuits offline and indexes
   alternatives by their exact polynomial signatures. Only nondominated graphs
   for a signature are retained under the current four-dimensional metric.
4. `GraphSearch` checks every proposed candidate against the original graph,
   including input count and ordered outputs, and searches a bounded beam of
   alternatives. It can retain a temporarily more expensive graph within the
   beam. It recomputes global sharing after local replacement.
5. `GraphPlan` carries validity, an equivalence certificate (or reflexivity for
   the fallback) and a checked non-regression bound under the selected score.
6. Existing `PreparedGraph` executes the chosen graph. No native recompilation
   is needed for another supported program or new numerical inputs.

The main proof obligations are `PolyGraph.signature_sound`,
`PolyGraph.equivalent_values`, `PolyGraph.equivalent_jets`,
`GraphPlan.values_sound`, `GraphPlan.jets_sound`, and `GraphPlan.costBound`.
The dual-number commutative-ring instance is proved from ring axioms. Equality
of signatures implies equality of values for every ring and consequently of
jets by interpretation in that ring. A full normal-form completeness theorem
is not currently supplied; rejection does not establish inequivalence.

## Implemented transformations

| Family | Implementation | Scope |
| --- | --- | --- |
| Shared DAG | `GraphEdit.prune`, `GraphBuilder.emit` | Dead code, commutative operation ordering and hash-consing. |
| Shared part + residual | `Families.sharedGraph` | Majority identical polynomial terms; includes all-except-one sums. |
| Scaled shared factor | `Families.scaledGraph` | Integer multiples of a common primitive polynomial, including rank-one affine maps. |
| Factor introduction | `Families.factoredGraph` | Bounded Horner-style variable extraction. |
| Balanced graph | `Families.polynomialGraph` | Balanced sums, with logarithmic dependency depth for a simple sum. |
| Overlapping intervals | `Families.prefixGraph` | Contiguous unit-coefficient intervals; shared prefix sums and corrections. |
| Local reformulation | `GraphEdit.cut`, `GraphEdit.replace` | Single-root bounded contiguous instruction windows; preserve other live users. |
| Sparse row factorization | `Row.factored_sound` | Generic `A = B C + R` row identity. |
| Affine recurrence | `Shared.Affine.compose_assoc`, `apply_compose` | Associative composition theorem; automatic recurrence detection/parallel scan backend not yet implemented. |
| Pairwise moments | `Moments.fastPairwise_sound` | Existing generic exact O(n) reformulation theorem. |

The prefix/except-one family theorems are parameterized by arbitrary finite
list lengths. The automatic polynomial recognizer still has certificate
resource limits. There is no general low-rank factorization search, FFT
recognizer, tensor-network optimizer, or general theorem synthesis in 0.2.

## Generalized elimination

`LinearSystem` stores sparse equations `z_k = sum_j a_kj z_j` plus output
rows. An elimination substitutes the selected row everywhere else, coalesces
contributions and removes its equation. `LinearSystem.eliminate_sound`
proves the solution invariant and `run_sound` proves it for any accepted
sequence. `Program.trace_ordered` and `LinearPlan.forward_solves` establish
that a valid SSA linearization satisfies the triangular equations.
`Graph.eliminateJacobian_sound` proves that every accepted complete order
produces input-only rows representing the derivative of the original graph.
`Graph.eliminateJacobianWorkspace_sound` connects the array-backed trace to
that theorem. This handles duplicate operands and duplicate outputs.

`EliminationPlan.plan` compares topological, reverse-topological and greedy
orders. For at most eight instructions (default exact limit seven) it also
searches every elimination choice, reusing prefix computations. The score is
lexicographic `(substitution products, peak row terms)`. The structural system
uses positive unit edge weights; no numerical cancellation is assumed.
This is a cost proxy, not a proof of minimum wall-clock time or of globally
optimal arbitrary arithmetic circuits. An independently enumerated permutation
oracle is tested. For large graphs, the current list-based elimination may
have substantial fill and planning cost; the existing matrix-free JVP/VJP
sweeps should remain the default for single seed directions.

```lean
import AxiomAD
open AxiomAD

def main : IO Unit := do
  let .ok p := GraphSearch.compile 2 [.mul (.input 0) (.input 1)]
    | throw (IO.userError "compile failed")
  let some order := EliminationPlan.plan p.selected.graph
    | throw (IO.userError "plan failed")
  let .ok rows := p.prepare.sparseJacobian (#[3, 4] : Array Int) order.order
    | throw (IO.userError "elimination failed")
  IO.println (repr (rows.system.apply (fun i => (#[1, 2] : Array Int).getD i 0)))
  -- [10]
```

## Atlas enumeration and portable archive

```sh
lake exe axiomad-atlas 2 3 10000 atlas-small.json
lake exe axiomad-atlas 2 5 1000000 atlas-million.json
```

The positional arguments are input count, maximum number of instructions,
maximum terminal candidates and output path. `GraphAtlas.build` accepts at
most six inputs, eight instructions and sixteen literal choices. The default
literal choices are -1, 0, 1, 2. At every register, the generator considers
literal, negation, addition and multiplication instructions using earlier
registers; the commutative operands are ordered, and an identical previous
instruction is not regenerated. It enumerates increasing instruction counts.
For each nonempty circuit the last instruction is its sole output. It counts
dead-code candidates toward the budget, but does not insert them. Input-only
programs are also included. This is **not** a count of all possible graph
topologies or arbitrary programs; different topological orders may describe
the same circuit. When a budget is reached, the last size stratum is only
partially covered. Each atlas has a fixed input count and single-output lookup.

The archive is JSON `{schemaVersion: 1, inputCount, graphs}`. The graphs are
portable SSA programs; the decoder validates shape and recomputes signatures
and costs rather than trusting saved claims. `lookup` independently checks
candidate equivalence again. The CLI writes only after a successful reload.
The archive is not an executable or a native binary. Elimination plans are
computed separately in this version. No proof file is needed to trust a match:
the same proven checker establishes the equivalence on load/use. The current
Pareto axes are arithmetic operations, operand edges (an AD work proxy),
critical-path depth and register count (not peak reverse-mode memory). Weights
are user configurable. Actual runtime kernel cost models are future work.

```lean
let text ← IO.FS.readFile "atlas-million.json"
let .ok atlas := GraphAtlas.decode {} text | throw (IO.userError "bad atlas")
let .ok plan := GraphSearch.optimize graph (some atlas) | throw (IO.userError "bad graph")
```

A manually triggered GitHub Actions workflow generates independent atlases for
1, 2, 3 and 4 boundary inputs, uploads JSON/statistics/checksum artifacts, and
does not run on normal pushes. Regular CI runs a small atlas smoke test.

## Resource limits and trust boundary

Defaults: 4096 registers/outputs, 512 nonzero monomials per register, degree 64,
8192 pairwise monomial products per multiplication, 1024 coefficient bits.
An over-budget original graph falls back to the original validated execution
program; an over-budget candidate is not accepted. The limits bound key
intermediate sizes, but are not a total CPU, RAM or archive-byte quota.
Default search is two rounds, beam width four, window width five, 128 cuts
and 256 certificate attempts. The caller can set these limits. Polynomial
rebuilding has an additional size-estimate guard. This is an experimental
compiler for locally supplied graphs; it is not a sandbox for hostile inputs.

The checker and mathematical semantics are proved. The search, pruning,
recognition, archive parser and cost predictions are not individually proved
complete or optimal. They are outside the equivalence trust boundary. Lean's
compiler/runtime, integer implementation and the standard ring instances
remain part of the executable trust base. The audits permit only Lean's
standard `propext`, `Classical.choice` and `Quot.sound` axioms; they reject
unexpected axioms, including `sorryAx`.
