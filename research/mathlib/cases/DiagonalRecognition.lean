import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

namespace AxiomADResearch.Diagonal

variable {K : Type} [Field K] [DecidableEq K] {n : Nat}

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

/-- The diagonal is stored independently of the dense input. -/
def recognize (A : Matrix (Fin n) (Fin n) K) : Option (Vector K n) :=
  if (List.finRange n).all (fun i => (List.finRange n).all fun j =>
    decide (i = j ∨ A i j = 0)) then
    some (Vector.ofFn fun i => A i i)
  else none

theorem recognize_sound (A : Matrix (Fin n) (Fin n) K) (d : Vector K n)
    (h : recognize A = some d) : A = Matrix.diagonal d.get := by
  unfold recognize at h
  split at h
  next hc =>
    cases h
    simp only [List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq] at hc
    ext i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      exact (get_ofFn' (fun i => A i i) i).symm
    · simp [Matrix.diagonal, hij, (hc i j).resolve_left hij]
  next => contradiction

theorem recognize_complete (A : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, i ≠ j → A i j = 0) : ∃ d, recognize A = some d := by
  have hc : (List.finRange n).all (fun i => (List.finRange n).all fun j =>
      decide (i = j ∨ A i j = 0)) = true := by
    simp only [List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq]
    intro i j
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr (h i j hij)
  exact ⟨Vector.ofFn (fun i => A i i), by unfold recognize; simp only [hc, ite_true]⟩

def applyPlan (d : Vector K n) (x : Fin n → K) : Fin n → K := fun i => d.get i * x i

theorem action (A : Matrix (Fin n) (Fin n) K) (d : Vector K n)
    (h : recognize A = some d) (x : Fin n → K) : A.mulVec x = applyPlan d x := by
  rw [recognize_sound A d h]
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal, applyPlan]

theorem transpose_action (A : Matrix (Fin n) (Fin n) K) (d : Vector K n)
    (h : recognize A = some d) (x : Fin n → K) : A.transpose.mulVec x = applyPlan d x := by
  rw [recognize_sound A d h]
  have he : (Matrix.diagonal d.get).transpose = Matrix.diagonal d.get := by
    ext i j
    by_cases hij : i = j
    · subst j; rfl
    · simp [Matrix.transpose_apply, Matrix.diagonal, hij, Ne.symm hij]
  rw [he]
  funext i
  exact Matrix.mulVec_diagonal d.get x i

#eval do
  let a : Matrix (Fin 3) (Fin 3) ℚ := fun i j => if i = j then i.val + 2 else 0
  let some d := recognize a | throw (IO.userError "diagonal rejected")
  unless applyPlan d (fun _ => 2) 2 == 8 do throw (IO.userError "diagonal action")
  unless (recognize (fun _ _ : Fin 2 => (1 : ℚ))).isNone do throw (IO.userError "non-diagonal accepted")
  unless (recognize (fun _ _ : Fin 0 => (0 : ℚ))).isSome do throw (IO.userError "empty rejected")
  IO.println "PASS diagonal recognition fixtures"

end AxiomADResearch.Diagonal
