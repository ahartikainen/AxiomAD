# Verification contract

## Scope

The formal core is Lean 4.36.0, using `Lean.Grind.CommRing` from Lean itself.
This deliberately avoids an external Mathlib build for the first milestone.
Exact integer and rational execution are tested. The proofs quantify over a
commutative ring; this is algebraic semantics, not an IEEE 754 model. The
current derivative is the formal polynomial directional derivative. For real
polynomials it is the ordinary derivative, but the explicit Mathlib real
calculus bridge is not yet a theorem in this repository.

## Main theorems

| Theorem | Statement in words |
| --- | --- |
| `Expr.eval_subst` | Input substitution preserves compositional evaluation. |
| `Expr.eval_congr_dependencies` | Agreement on all possible dependencies suffices for equal values. |
| `Expr.partial_zero_of_independent` | Missing dependency implies exactly zero partial. |
| `Expr.directional_correct` | Symbolic directional expression matches executable forward jet. |
| `Expr.taylor_eval` | Full polynomial coefficient evaluation equals evaluating on `x+t*v`. |
| `Expr.taylor_c1` | The forward jet tangent is precisely the first-order coefficient. |
| `Expr.degree_sound` | The coefficient-list length is bounded by the structural degree plus one. |
| `Expr.optimize_jet` | Constant folding and algebraic simplification preserve primal and tangent. |
| `Expr.specialize_sound` | Data specialization agrees with the original under the bound inputs. |
| `Row.apply_coalesce`, `Row.apply_prune` | Merging equal coordinates and dropping exact zeros preserve operator action. |
| `Row.apply_substitute` | Eliminating an intermediate coordinate preserves the composed linear operator. |
| `LinearPlan.reverse_sound` | Reverse pullback is adjoint to forward propagation. |
| `Program.jvp_symbolic`, `Program.vjp_symbolic` | Shared-register derivative programs agree with symbolic jets. |
| `Graph.valid_bounds` | A validated graph has in-range writes and operands. |
| `Graph.check_sound`, `Graph.check_jets_sound` | Accepted compiled graphs match the certified source values and jets. |
| `Dense.trace_refines`, `Dense.reverse_refines` | Array-backed trace and reverse sweep refine the reference semantics. |
| `Dense.forward_refines`, `Dense.eval_refines` | Array-backed JVP and value execution refine the reference. |
| `Graph.vjpWorkspace_sound`, `Graph.jvpWorkspace_sound` | Actual array-backed workspace derivatives agree with the symbolic jets of a valid graph. |
| `Plan.values_sound`, `Plan.jets_sound` | The selected and checked graph preserves original-model values and jets. |
| `Moments.fastPairwise_sound` | Linear-time moments algorithm equals the pairwise definition. |

`Expr.jet_expansion` provides a remainder-divisibility lemma. The stronger
Taylor coefficient theorems establish an exact polynomial identity in the
line parameter, avoiding a misleading derivative claim based on a remainder
that could otherwise be selected separately at each parameter value.

## Audit

```sh
lake --no-cache --wfail build
python scripts/audit.py
lake env lean Audit.lean
lake exe axiomad-tests
```

`--wfail` rejects warnings including admitted proofs. The Python script audits
public theorem declarations via `#print axioms`. `Audit.lean` independently
traverses the imported kernel environment by source module, including private
and generated declarations. Its allowlist is the conventional Lean kernel
axioms `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`, custom
axiom, native-decision axiom, or other unexpected axiom is permitted.

Initial local Linux result: 112 public theorems; whole-environment audit of
1,180 declarations including 555 theorem declarations; zero unexpected axioms.
All 50 native build jobs passed, as did the regression test suite. Numbers
will change as modules are added; CI discovers them dynamically.

## Trust boundaries and open obligations

- Lean's kernel, its compiler, native runtime and hardware are trusted. A
  kernel-checked theorem is not a proof of the C compiler or CPU.
- Source graph construction is validated by an executable certificate checker;
  the hash-table builder is not independently verified as complete or optimal.
- Workspace theorems have explicit validity, length and seed-bound hypotheses.
  Public wrapper length checks, JSON parser and extraction are tested; a full
  formal wrapper and serialization round-trip theorem is pending.
- Exact rewrites do not imply bitwise floating-point equivalence or an error
  bound. No Float backend or claim of numerical certification yet.
- Full Taylor coefficient construction is a reference algorithm; efficient
  truncated Taylor mode and mixed/higher-order operators are later work.
- Low-rank, tensor, implicit, nonsmooth, and dynamic programs are not yet in
  the grammar. No correctness claim for Stan/PyMC/JAX importers or Rust, which
  do not yet exist.
- The cost model is a heuristic; tests check the selected instruction count
  is no larger than the original. This is not a proof of time optimality.

## Regression strategy

Tests cover exact values, JVP/VJP and gradients, repeated operands and output
seeds, zero sizes, malformed and unsupported-version bytecode, incorrect
source certificates, algebraic cancellation, data specialization, higher
order via symbolic differentiation, Taylor coefficients, exact rationals,
model family classification, and pairwise moments. The deterministic model
suite builds 200 two-output expressions and checks original, rewritten and
selected plans against independent reference semantics and Taylor identities.
Future work: mutation testing, independently generated adversarial graphs,
external differential tests, floating-point reference bounds and Rust
refinement checks.

## 0.2 graph and elimination certificates

The exact dual-number ring and sparse multivariate polynomial interpreter
establish graph equivalence for all exact commutative rings and formal jets.
The executable certificate checker walks a bounded register array and does
not expand source expressions. The graph optimizer can therefore propose
factorization, shared variables and replacements without trusting its own
heuristics. The final plan carries a checked cost bound. `LinearSystem`
proves preservation of the solution equations and output rows at each vertex
elimination; the SSA trace is proven to solve those equations. The array trace
refines that specification. See [GraphAtlas](graph-atlas.md) for detailed
proof names, limitations and the distinction between search and correctness.
