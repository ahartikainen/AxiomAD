import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace AxiomADResearch.OrderedDotCertificate

/-- A trace supplies represented intermediate results, not the operands.
Operands come from the independently bound input list. The checker uses exact
rationals and therefore does not assume a global machine rounding oracle. -/
inductive Step where
  | split (product total : ℚ)
  | fused (total : ℚ)

def Step.total : Step → ℚ
  | .split _ total => total
  | .fused total => total

def Step.budget (step : Step) (prev : ℚ) (ab : ℚ × ℚ) : ℚ :=
  match step with
  | .split product total => |product - ab.1 * ab.2| + |total - (prev + product)|
  | .fused total => |total - (prev + ab.1 * ab.2)|

theorem local_sound (step : Step) (prev : ℚ) (ab : ℚ × ℚ) :
    |step.total - (prev + ab.1 * ab.2)| ≤ step.budget prev ab := by
  cases step with
  | fused total => exact le_rfl
  | split product total =>
    change |total - (prev + ab.1 * ab.2)| ≤
      |product - ab.1 * ab.2| + |total - (prev + product)|
    rw [show total - (prev + ab.1 * ab.2) =
      (product - ab.1 * ab.2) + (total - (prev + product)) by ring]
    exact abs_add_le _ _

theorem local_nonneg (step : Step) (prev : ℚ) (ab : ℚ × ℚ) : 0 ≤ step.budget prev ab :=
  (abs_nonneg _).trans (local_sound step prev ab)

/-- All input pairs, including repeated pairs and empty rows, are retained. -/
def dot (xs : List (ℚ × ℚ)) : ℚ := (xs.map fun ab => ab.1 * ab.2).sum

/-- The state holds the last reported accumulator and the sum of local error
budgets. Mismatched trace/input lengths are rejected, rather than zip-truncated. -/
def audit (prev : ℚ) : List (ℚ × ℚ) → List Step → Option (ℚ × ℚ)
  | [], [] => some (prev, 0)
  | ab :: xs, s :: ss => (audit s.total xs ss).map fun p => (p.1, s.budget prev ab + p.2)
  | _, _ => none

theorem audit_shape (prev : ℚ) (xs : List (ℚ × ℚ)) (ss : List Step) (p : ℚ × ℚ)
    (h : audit prev xs ss = some p) : xs.length = ss.length := by
  induction xs generalizing prev ss p with
  | nil => cases ss <;> simp [audit] at h ⊢
  | cons ab xs ih =>
    cases ss with
    | nil => simp [audit] at h
    | cons s ss =>
      cases ha : audit s.total xs ss with
      | none => simp [audit, ha] at h
      | some q => simp [ih s.total ss q ha]

theorem audit_total (prev : ℚ) (xs : List (ℚ × ℚ)) (ss : List Step)
    (h : xs.length = ss.length) : ∃ p, audit prev xs ss = some p := by
  induction xs generalizing prev ss with
  | nil =>
    cases ss with
    | nil => exact ⟨(prev, 0), rfl⟩
    | cons s ss => simp at h
  | cons ab xs ih =>
    cases ss with
    | nil => simp at h
    | cons s ss =>
      have hn : xs.length = ss.length := by simpa using h
      obtain ⟨p,hp⟩ := ih s.total ss hn
      exact ⟨(p.1, s.budget prev ab + p.2), by simp [audit, hp]⟩

theorem audit_sound (prev : ℚ) (xs : List (ℚ × ℚ)) (ss : List Step) (p : ℚ × ℚ)
    (h : audit prev xs ss = some p) : |p.1 - (prev + dot xs)| ≤ p.2 := by
  induction xs generalizing prev ss p with
  | nil =>
    cases ss with
    | nil => simp [audit] at h; subst p; simp [dot]
    | cons s ss => simp [audit] at h
  | cons ab xs ih =>
    cases ss with
    | nil => simp [audit] at h
    | cons s ss =>
      cases ha : audit s.total xs ss with
      | none => simp [audit,ha] at h
      | some q =>
        have ht := ih s.total ss q ha
        simp [audit,ha] at h
        subst p
        change |q.1 - (prev + (ab.1 * ab.2 + dot xs))| ≤ s.budget prev ab + q.2
        rw [show q.1 - (prev + (ab.1 * ab.2 + dot xs)) =
          (s.total - (prev + ab.1 * ab.2)) + (q.1 - (s.total + dot xs)) by ring]
        exact (abs_add_le _ _).trans (add_le_add (local_sound s prev ab) ht)

theorem audit_nonneg (prev : ℚ) (xs : List (ℚ × ℚ)) (ss : List Step) (p : ℚ × ℚ)
    (h : audit prev xs ss = some p) : 0 ≤ p.2 :=
  (abs_nonneg _).trans (audit_sound prev xs ss p h)

/-- Also binds the external reported output to the last accumulator. A caller
must still bind the trace operands to the actual model and execution. -/
def accept (prev : ℚ) (xs : List (ℚ × ℚ)) (ss : List Step) (reported tol : ℚ) : Bool :=
  match audit prev xs ss with
  | none => false
  | some p => decide (p.1 = reported ∧ p.2 ≤ tol)

theorem accept_sound (prev : ℚ) (xs : List (ℚ × ℚ)) (ss : List Step) (reported tol : ℚ)
    (h : accept prev xs ss reported tol = true) :
    xs.length = ss.length ∧ |reported - (prev + dot xs)| ≤ tol := by
  unfold accept at h
  cases ha : audit prev xs ss with
  | none => simp [ha] at h
  | some p =>
    rw [ha] at h
    obtain ⟨he,hb⟩ := of_decide_eq_true h
    refine ⟨audit_shape prev xs ss p ha, ?_⟩
    rw [← he]
    exact (audit_sound prev xs ss p ha).trans hb

theorem negative_tolerance_rejected (prev : ℚ) (xs : List (ℚ × ℚ)) (ss : List Step)
    (reported tol : ℚ) (h : tol < 0) : accept prev xs ss reported tol = false := by
  cases he : accept prev xs ss reported tol with
  | false => rfl
  | true => exact False.elim ((not_le_of_gt h) ((abs_nonneg _).trans
      (accept_sound prev xs ss reported tol he).2))

/-- Separate or fused evaluation schedules can differ in their represented
values. This is a checked bound on their disagreement for the same operands. -/
theorem schedule_difference (prev : ℚ) (xs : List (ℚ × ℚ)) (a b : List Step)
    (pa pb : ℚ × ℚ) (ha : audit prev xs a = some pa) (hb : audit prev xs b = some pb) :
    |pa.1 - pb.1| ≤ pa.2 + pb.2 := by
  calc
    _ ≤ |pa.1 - (prev + dot xs)| + |(prev + dot xs) - pb.1| := abs_sub_le _ _ _
    _ ≤ _ := by
      rw [abs_sub_comm (prev + dot xs) pb.1]
      exact add_le_add (audit_sound prev xs a pa ha) (audit_sound prev xs b pb hb)

/-- Accepted rational bounds are also bounds in the ideal real semantics. -/
theorem accept_real_sound (prev : ℚ) (xs : List (ℚ × ℚ)) (ss : List Step) (reported tol : ℚ)
    (h : accept prev xs ss reported tol = true) :
    |(reported : ℝ) - ((prev : ℝ) + (dot xs : ℝ))| ≤ (tol : ℝ) := by
  exact_mod_cast (accept_sound prev xs ss reported tol h).2

/-- The rational dot product is exactly the real dot product of the
represented operands, not an approximation to that dot product. -/
theorem dot_cast (xs : List (ℚ × ℚ)) :
    (dot xs : ℝ) = (xs.map fun ab => (ab.1 : ℝ)*(ab.2 : ℝ)).sum := by
  induction xs with
  | nil => simp [dot]
  | cons ab xs ih =>
    change (((ab.1*ab.2 + dot xs : ℚ)) : ℝ) =
      (ab.1 : ℝ)*(ab.2 : ℝ) + (xs.map fun ab => (ab.1 : ℝ)*(ab.2 : ℝ)).sum
    push_cast
    rw [ih]

theorem accept_real_dot_sound (prev : ℚ) (xs : List (ℚ × ℚ)) (ss : List Step)
    (reported tol : ℚ) (h : accept prev xs ss reported tol = true) :
    |(reported : ℝ) - ((prev : ℝ) + (xs.map fun ab => (ab.1 : ℝ)*(ab.2 : ℝ)).sum)| ≤
      (tol : ℝ) := by
  rw [← dot_cast]
  exact accept_real_sound prev xs ss reported tol h

/-- When accumulating into an already approximated adjoint, preserve its
previous error budget rather than silently treating that adjoint as exact. -/
theorem accept_initial_error (prev : ℚ) (xs : List (ℚ × ℚ)) (ss : List Step)
    (reported tol : ℚ) (exactPrev e : ℝ) (h : accept prev xs ss reported tol = true)
    (he : |(prev : ℝ)-exactPrev| ≤ e) :
    |(reported : ℝ) - (exactPrev + (xs.map fun ab => (ab.1 : ℝ)*(ab.2 : ℝ)).sum)| ≤
      (tol : ℝ) + e := by
  rw [← dot_cast]
  have hs := accept_real_sound prev xs ss reported tol h
  have hd : (prev : ℝ) + (dot xs : ℝ) - (exactPrev + (dot xs : ℝ)) = (prev : ℝ)-exactPrev := by ring
  apply (abs_sub_le (reported : ℝ) ((prev : ℝ) + (dot xs : ℝ)) _).trans
  rw [hd]
  exact add_le_add hs he

-- Exact arithmetic fixtures exercise both schedules and malformed traces.
example : accept 0 [(2,3), (4,5)] [.split 6 6, .split 20 26] 26 0 = true := by norm_num [accept, audit, Step.budget, Step.total]
example : accept 0 [(2,3), (4,5)] [.fused 6, .fused 26] 26 0 = true := by norm_num [accept, audit, Step.budget, Step.total]
example : accept 0 [(2,3), (4,5)] [.split 7 6, .fused 26] 26 1 = false := by norm_num [accept, audit, Step.budget, Step.total]
example : accept 0 [(2,3), (4,5)] [.split 7 6, .fused 26] 26 2 = true := by norm_num [accept, audit, Step.budget, Step.total]
example : accept 0 [(2,3), (4,5)] [.fused 6] 6 100 = false := by norm_num [accept, audit, Step.budget, Step.total]
example : accept 0 [(2,3)] [.fused 6, .fused 6] 6 100 = false := by norm_num [accept, audit, Step.budget, Step.total]
example : accept 0 [(2,3)] [.fused 6] 7 100 = false := by norm_num [accept, audit, Step.budget, Step.total]
example : accept 3 [] [] 3 0 = true := by norm_num [accept, audit, Step.budget, Step.total]
example : accept 3 [] [] 3 (-1) = false := by norm_num [accept, audit, Step.budget, Step.total]

end AxiomADResearch.OrderedDotCertificate
