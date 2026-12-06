import AxiomAD.Runtime
import AxiomAD.Dual

/-! Matrix-free higher-order AD by running the existing reverse sweep over
first-order dual numbers. Exact commutative-ring semantics only. -/
namespace AxiomAD

namespace HigherOrder
variable {R : Type} [Lean.Grind.CommRing R]

/-- A fixed output seed has zero tangent. -/
def fixedSeeds (w : Row R) : Row (Dual R) :=
  w.map fun (i,c) => (i, ⟨c,0⟩)

theorem fixedSeeds_bounded (w : Row R) (n : Nat) (h : Dense.boundedRow w n) :
    Dense.boundedRow (fixedSeeds w) n := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact h q hq

/-- The two components of a weighted dual reduction, with fixed seeds. -/
theorem fixedSeeds_tangent (w : Row R) (x : Env (Dual R)) :
    (Row.apply x (fixedSeeds w)).tangent = Row.apply (fun i => (x i).tangent) w := by
  induction w with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i,c⟩
    change (Dual.add (Dual.mul ⟨c,0⟩ (x i)) (Row.apply x (fixedSeeds rest))).tangent = _
    simp [Dual.add, Dual.mul, Row.apply, ih]
    grind

/-- A symbolic coordinate derivative is the coordinate component of the jet. -/
theorem deriveAt_eval (e : Expr) (x : Env R) (j : Nat) :
    Expr.eval x (e.deriveAt j) = (Expr.jet x (Dense.delta j) e).2 := by
  rw [Expr.deriveAt, Expr.directional_correct]
  congr 2
  funext i
  by_cases h : i = j
  · subst i; simp [Expr.eval, Dense.delta]; grind
  · simp [Expr.eval, Dense.delta, h, Ne.symm h]; grind

/-- The tangent of the reverse result is the directional jet of each
symbolic coordinate derivative, without building any of these expressions
at runtime. The dual workspace stores primal values and input directions. -/
theorem workspace_hvp_sound (g : Graph) (a : Array (Dual R)) (w : Row R)
    (hg : g.valid = true) (ha : a.size = g.registerCount)
    (hw : Dense.boundedRow w a.size) (j : Nat) :
    (Dense.read (g.vjpWorkspace a (fixedSeeds w)).2 j).tangent =
      Row.apply (fun k => (Expr.jet (fun i => (Dense.read a i).primal)
        (fun i => (Dense.read a i).tangent)
        ((Program.symbolic g.instructions.toList Expr.input k).deriveAt j)).2) w := by
  rw [Graph.vjpWorkspace_sound g a (fixedSeeds w) hg ha (fixedSeeds_bounded w a.size hw) j,
      fixedSeeds_tangent]
  congr 1
  funext k
  rw [← deriveAt_eval]
  exact congrArg Dual.tangent (Dual.eval_jet _ _ _)

end HigherOrder

namespace PreparedGraph
variable {R : Type} [Lean.Grind.CommRing R]

/-- Weighted value, directional value, gradient and Hessian-vector product.
The output weights are fixed, not differentiated. A single dual-valued VJP
reuses the existing primal and reverse graph execution. -/
def valueVjpHvp (p : PreparedGraph) (x v w : Array R) :
    Except String (Array R × Array R × Array R × Array R) := do
  p.checkInputs x
  p.checkInputs v
  let dual := x.zipWith (fun a b => (⟨a,b⟩ : Dual R)) v
  let seeds := w.map fun c => (⟨c,0⟩ : Dual R)
  let (values, adjoints) ← p.valueAndVjp dual seeds
  return (values.map Dual.primal, values.map Dual.tangent,
    adjoints.map Dual.primal, adjoints.map Dual.tangent)

/-- Scalar objective: value, directional value, gradient and HVP. -/
def valueGradHvp (p : PreparedGraph) (x v : Array R) :
    Except String (R × R × Array R × Array R) := do
  if p.graph.outputs.size != 1 then throw "HVP requires exactly one output"
  let (values, tangents, grad, hvp) ← p.valueVjpHvp x v #[1]
  return (values.getD 0 0, tangents.getD 0 0, grad, hvp)

end PreparedGraph
end AxiomAD
