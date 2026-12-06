import AxiomAD.Runtime

/-! Arbitrary sparse vertex elimination. The mathematical invariant is that
all remaining equations and output rows have the same values on every solution
of the original triangular linearized system. The order can be chosen by an
untrusted cost heuristic, or enumerated offline. -/
namespace AxiomAD

namespace Row
variable {R : Type} [Lean.Grind.CommRing R]

def uses (k : Nat) (r : Row R) : Bool := r.any (fun p => p.1 == k)

def replace (k : Nat) (r a : Row R) : Row R :=
  if uses k a then coalesce (substitute k r a) else a

theorem apply_congr (r : Row R) (x y : Env R) (h : ∀ p ∈ r, x p.1 = y p.1) :
    apply x r = apply y r := by
  induction r with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i,c⟩
    simp only [apply]
    rw [h (i,c) (by simp),ih (fun q hq => h q (by simp [hq]))]

theorem apply_replace (k : Nat) (r a : Row R) (x : Env R)
    (h : x k = apply x r) : apply x (replace k r a) = apply x a := by
  unfold replace
  split
  · rw [apply_coalesce,apply_substitute,← h]
    congr 1; funext j; by_cases hj : j = k <;> simp [write,hj]
  · rfl

end Row

namespace LinearPlan
variable {R : Type} [Lean.Grind.CommRing R]

/-- The triangular SSA property for linearized local equations. -/
def orderedFrom (next : Nat) : List (Local R) → Prop
  | [] => True
  | s :: ss => s.target = next ∧ (∀ p ∈ s.row, p.1 < next) ∧ orderedFrom (next+1) ss

theorem forward_preserves (ss : List (Local R)) (next : Nat) (v : Env R)
    (h : orderedFrom next ss) (i : Nat) (hi : i < next) : forward ss v i = v i := by
  induction ss generalizing next v with
  | nil => rfl
  | cons s ss ih =>
    simp only [orderedFrom] at h
    simp only [forward]
    rw [ih (next+1) (s.forward v) h.2.2 (by omega)]
    simp [Local.forward,write,h.1,show i ≠ next by omega]

def solves (ss : List (Local R)) (v : Env R) : Prop :=
  ∀ s ∈ ss, v s.target = Row.apply v s.row

theorem forward_solves (ss : List (Local R)) (next : Nat) (v : Env R)
    (h : orderedFrom next ss) : solves ss (forward ss v) := by
  induction ss generalizing next v with
  | nil => simp [solves]
  | cons s ss ih =>
    simp only [orderedFrom] at h
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with he | ht
    · subst t
      simp only [forward]
      rw [forward_preserves ss (next+1) (s.forward v) h.2.2 s.target (by omega)]
      have hr : Row.apply (forward ss (s.forward v)) s.row = Row.apply v s.row := by
        apply Row.apply_congr
        intro p hp
        have hp' := h.2.1 p hp
        rw [forward_preserves ss (next+1) (s.forward v) h.2.2 p.1 (by omega)]
        simp [Local.forward,write,h.1,show p.1 ≠ next by omega]
      rw [hr]; simp [Local.forward]
    · exact ih (next+1) (s.forward v) h.2.2 t ht

end LinearPlan

namespace Program
variable {R : Type} [Lean.Grind.CommRing R]

theorem trace_ordered (p : List Instr) (x : Env R) (n : Nat)
    (h : Graph.validFrom n p = true) : LinearPlan.orderedFrom n (trace p x).2 := by
  induction p generalizing n x with
  | nil => trivial
  | cons i rest ih =>
    simp [Graph.validFrom] at h
    simp only [trace,LinearPlan.orderedFrom]
    refine ⟨h.1.1,?_,ih (i.eval x) (n+1) h.2⟩
    have hb := Op.row_bounded i.op x n h.1.2
    exact hb
end Program

/-- Equations plus selected output rows. Output rows can be arbitrary cotangent
seeds, not just individual output coordinates. -/
structure LinearSystem (R : Type) where
  equations : List (Local R)
  outputs : List (Row R)
  deriving Repr

namespace LinearSystem
variable {R : Type} [Lean.Grind.CommRing R]

def apply (s : LinearSystem R) (x : Env R) : List R := s.outputs.map (Row.apply x)

def terms (s : LinearSystem R) : Nat :=
  (s.equations.map (fun q => q.row.length)).sum + (s.outputs.map List.length).sum

/-- Number of scalar products introduced by substituting a sparse row.
Unit-cost proxy: literal multiplications and exact cancellations are not priced
separately. Includes equation and output rows. -/
def stepWork (s : LinearSystem R) (q : Local R) : Nat :=
  let occurrences (r : Row R) := (r.filter (fun p => p.1 == q.target)).length
  q.row.length * (((s.equations.filter (fun t => t.target != q.target)).map
    (fun t => occurrences t.row)).sum + (s.outputs.map occurrences).sum)

def eliminate (s : LinearSystem R) (q : Local R) : LinearSystem R :=
  ⟨(s.equations.filter (fun t => t.target != q.target)).map
    (fun t => {t with row := Row.replace q.target q.row t.row}),
   s.outputs.map (Row.replace q.target q.row)⟩

theorem eliminate_sound (s : LinearSystem R) (q : Local R) (v : Env R)
    (hq : q ∈ s.equations) (h : LinearPlan.solves s.equations v) :
    LinearPlan.solves (s.eliminate q).equations v ∧ (s.eliminate q).apply v = s.apply v := by
  have he := h q hq
  constructor
  · intro t ht
    simp only [eliminate,List.mem_map,List.mem_filter] at ht
    obtain ⟨u,hu,rfl⟩ := ht
    simp only [Row.apply_replace _ _ _ _ he]
    exact h u hu.1
  · simp [apply,eliminate,List.map_map,Function.comp_def,Row.apply_replace _ _ _ _ he]

/-- The state keeps only the order-independent mathematical invariant. The
recorded cost and peak number of row terms describe this particular order. -/
structure Result (R : Type) where
  system : LinearSystem R
  work : Nat
  peakTerms : Nat
  deriving Repr

def run (s : LinearSystem R) : List Nat → Option (Result R)
  | [] => some ⟨s,0,s.terms⟩
  | k :: ks => do
    let q ← s.equations.find? (fun q => q.target == k)
    let r ← run (s.eliminate q) ks
    return ⟨r.system, s.stepWork q + r.work, max s.terms r.peakTerms⟩

theorem run_sound (s : LinearSystem R) (order : List Nat) (r : Result R) (v : Env R)
    (h : LinearPlan.solves s.equations v) (hr : run s order = some r) :
    LinearPlan.solves r.system.equations v ∧ r.system.apply v = s.apply v := by
  induction order generalizing s r with
  | nil => simp [run] at hr; subst r; exact ⟨h,rfl⟩
  | cons k ks ih =>
    simp only [run] at hr
    cases hq : s.equations.find? (fun q => q.target == k) with
    | none => simp [hq] at hr
    | some q =>
      have hm := List.mem_of_find?_eq_some hq
      have hs := eliminate_sound s q v hm h
      cases ht : run (s.eliminate q) ks with
      | none => simp [hq,ht] at hr
      | some t =>
        simp [hq,ht] at hr; subst r
        have h' := ih (s.eliminate q) t hs.1 ht
        exact ⟨h'.1,h'.2.trans hs.2⟩

def inputOnly (n : Nat) (s : LinearSystem R) : Bool :=
  s.equations.isEmpty && s.outputs.all (fun r => r.all (fun p => p.1 < n))

theorem inputOnly_apply (n : Nat) (s : LinearSystem R) (x y : Env R)
    (h : s.inputOnly n = true) (he : ∀ i, i < n → x i = y i) : s.apply x = s.apply y := by
  simp [inputOnly] at h
  unfold apply
  apply List.map_congr_left
  intro r hr
  exact Row.apply_congr r x y (fun p hp => he p.1 (h.2 r hr p.1 p.2 hp))

end LinearSystem

namespace Graph
variable {R : Type} [Lean.Grind.CommRing R]

def derivativeSystem (g : Graph) (x : Env R) : LinearSystem R :=
  ⟨(Program.trace g.instructions.toList x).2, g.outputs.toList.map (fun j => [(j,1)])⟩

def eliminateJacobian (g : Graph) (x : Env R) (order : List Nat) : Option (LinearSystem.Result R) := do
  if !g.valid then none else
    let r ← (g.derivativeSystem x).run order
    if r.system.inputOnly g.inputCount then some r else none

/-- Every accepted elimination order yields rows for the same derivative as the
original graph, not just the usual reverse-topological order. -/
theorem eliminateJacobian_sound (g : Graph) (x v : Env R) (order : List Nat)
    (r : LinearSystem.Result R) (hr : g.eliminateJacobian x order = some r) :
    r.system.apply v = g.expressions.map (fun e => (Expr.jet x v e).2) := by
  unfold eliminateJacobian at hr
  split at hr
  · contradiction
  · rename_i hg
    have hv : g.valid = true := by simpa using hg
    cases he : (g.derivativeSystem x).run order with
    | none => simp [he] at hr
    | some t =>
      simp [he] at hr
      obtain ⟨hi,hr⟩ := hr
      subst r
      have ho := Program.trace_ordered g.instructions.toList x g.inputCount
        (Bool.and_eq_true_iff.mp hv).1
      let w := LinearPlan.forward (Program.trace g.instructions.toList x).2 v
      have hs : LinearPlan.solves (g.derivativeSystem x).equations w :=
        LinearPlan.forward_solves _ _ _ ho
      have hrun := LinearSystem.run_sound (g.derivativeSystem x) order t w hs he
      rw [LinearSystem.inputOnly_apply g.inputCount t.system v w hi
        (fun i h => (LinearPlan.forward_preserves _ _ _ ho i h).symm),hrun.2]
      unfold LinearSystem.apply derivativeSystem
      simp only [List.map_map,Function.comp_def,Row.apply]
      have hjet := Program.jvp_symbolic g.instructions.toList Expr.input x v
      change (fun j => (Expr.jet x v (Program.symbolic g.instructions.toList Expr.input j)).2) = w at hjet
      simp [Graph.expressions,List.map_map,Function.comp_def,hjet];
      intro i _; grind

/-- Use the same array-backed primal trace as the existing JVP/VJP runtime.
The resulting sparse Jacobian can be reused for several seed directions. -/
def derivativeSystemWorkspace (g : Graph) (a : Array R) : LinearSystem R :=
  ⟨(Dense.trace g.instructions.toList a).2,g.outputs.toList.map (fun j => [(j,1)])⟩

theorem derivativeSystemWorkspace_refines (g : Graph) (a : Array R)
    (hg : g.valid = true) (ha : a.size = g.registerCount) :
    g.derivativeSystemWorkspace a = g.derivativeSystem (Dense.read a) := by
  have hi : ∀ i ∈ g.instructions.toList, i.target < a.size := by
    intro i hi; rw [ha]; exact (g.valid_bounds hg i hi).1
  have ht := congrArg Prod.snd (Dense.trace_refines g.instructions.toList a hi)
  change (Dense.trace g.instructions.toList a).2 = (Program.trace g.instructions.toList (Dense.read a)).2 at ht
  simp [derivativeSystemWorkspace,derivativeSystem,ht]

def eliminateJacobianWorkspace (g : Graph) (a : Array R) (order : List Nat) : Option (LinearSystem.Result R) := do
  if !g.valid || a.size != g.registerCount then none else
    let r ← (g.derivativeSystemWorkspace a).run order
    if r.system.inputOnly g.inputCount then some r else none

theorem eliminateJacobianWorkspace_refines (g : Graph) (a : Array R) (order : List Nat)
    (hg : g.valid = true) (ha : a.size = g.registerCount) :
    g.eliminateJacobianWorkspace a order = g.eliminateJacobian (Dense.read a) order := by
  simp [eliminateJacobianWorkspace,eliminateJacobian,hg,ha,derivativeSystemWorkspace_refines g a hg ha]

theorem eliminateJacobianWorkspace_sound (g : Graph) (a : Array R) (order : List Nat)
    (r : LinearSystem.Result R) (v : Env R) (hg : g.valid = true) (ha : a.size = g.registerCount)
    (h : g.eliminateJacobianWorkspace a order = some r) :
    r.system.apply v = g.expressions.map (fun e => (Expr.jet (Dense.read a) v e).2) := by
  rw [eliminateJacobianWorkspace_refines g a order hg ha] at h
  exact eliminateJacobian_sound g (Dense.read a) v order r h

end Graph
namespace PreparedGraph
variable {R : Type} [Lean.Grind.CommRing R]

def sparseJacobian (p : PreparedGraph) (x : Array R) (order : List Nat) : Except String (LinearSystem.Result R) := do
  p.checkInputs x
  match p.graph.eliminateJacobianWorkspace (p.workspace x) order with
  | some r => pure r
  | none => throw "Elimination order did not produce an input-only Jacobian"
end PreparedGraph

end AxiomAD
