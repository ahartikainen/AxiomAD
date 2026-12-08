import BinaryRangeReduction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace AxiomADResearch.Round58NativeCertificates
open BinaryRangeReduction SpecialFunctionCertificate
open Set
set_option maxHeartbeats 1000000

/-- The reported number may be the exact rational decoding of a machine word.
    Both approximation and rounding error are checked independently. -/
def acceptBall (mid radius reported tol : ℚ) : Bool :=
  decide (0 ≤ radius ∧ |reported-mid|+radius ≤ tol)

theorem accept_ball_sound (mid radius reported tol : ℚ) (x : ℝ)
    (hx : |x-(mid:ℝ)| ≤ (radius:ℝ))
    (h : acceptBall mid radius reported tol = true) :
    |(reported:ℝ)-x| ≤ (tol:ℝ) := by
  have hq : 0 ≤ radius ∧ |reported-mid|+radius ≤ tol := of_decide_eq_true h
  have hr : |(reported:ℝ)-(mid:ℝ)|+(radius:ℝ) ≤ (tol:ℝ) := by exact_mod_cast hq.2
  calc
    _ = |((reported:ℝ)-(mid:ℝ))+((mid:ℝ)-x)| := by congr 1; ring
    _ ≤ |(reported:ℝ)-(mid:ℝ)|+|(mid:ℝ)-x| := abs_add_le _ _
    _ ≤ (tol:ℝ) := by rw [abs_sub_comm (mid:ℝ) x]; linarith

/-- Independent checker for the cancellation-sensitive log(1+r)-r kernel. -/
def acceptLog1pmx (r reported tol : ℚ) (n : ℕ) : Bool :=
  if -1 < r then acceptBall (logApprox (1+r) n-r) (logRadius (1+r) n) reported tol else false

theorem accept_log1pmx_sound (r reported tol : ℚ) (n : ℕ)
    (h : acceptLog1pmx r reported tol n = true) :
    |(reported:ℝ)-(Real.log (1+(r:ℝ))-(r:ℝ))| ≤ (tol:ℝ) := by
  unfold acceptLog1pmx at h
  split at h
  next hr =>
    have he := log_error (1+r) n (by linarith)
    apply accept_ball_sound (logApprox (1+r) n-r) (logRadius (1+r) n) reported tol _ _ h
    push_cast at he ⊢
    rw [show Real.log (1+(r:ℝ))-(r:ℝ)-((logApprox (1+r) n:ℝ)-(r:ℝ)) = Real.log (1+(r:ℝ))-(logApprox (1+r) n:ℝ) by ring]
    exact he
  next _ => contradiction

noncomputable def forward (w : ℝ) : ℝ := w*Real.exp w

theorem forward_derivative (w : ℝ) : HasDerivAt forward (Real.exp w*(1+w)) w := by
  convert (hasDerivAt_id w).fun_mul (Real.hasDerivAt_exp w) using 1
  · rfl
  · simp only [id_eq]
    ring

theorem principal_mono : StrictMonoOn forward (Ici (-1:ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (-1:ℝ))
    (continuous_iff_continuousAt.mpr fun w => (forward_derivative w).continuousAt).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(forward_derivative x).deriv]
  exact mul_pos (Real.exp_pos _) (by change -1 < x at hx; linarith)

theorem lower_anti : StrictAntiOn forward (Iic (-1:ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic (-1:ℝ))
    (continuous_iff_continuousAt.mpr fun w => (forward_derivative w).continuousAt).continuousOn
  intro x hx
  rw [interior_Iic] at hx
  rw [(forward_derivative x).deriv]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by change x < -1 at hx; linarith)

/-- Range-reduced rational exp evaluated independently at each endpoint. -/
def forwardBounds (w : ℚ) (n : ℕ) : Option Bounds := do
  let e ← expAutoPrec w n n
  if w < 0 then pure ⟨w*e.hi,w*e.lo⟩ else pure ⟨w*e.lo,w*e.hi⟩

theorem forward_bounds_sound (w : ℚ) (n : ℕ) (b : Bounds)
    (h : forwardBounds w n = some b) : b.encloses (forward w) := by
  unfold forwardBounds at h
  obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp h
  have hb := exp_auto_prec_sound _ _ _ _ he
  unfold Bounds.encloses at hb ⊢
  unfold forward
  split at h
  next hw =>
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    push_cast
    have hw' : (w:ℝ) ≤ 0 := by exact_mod_cast hw.le
    exact ⟨mul_le_mul_of_nonpos_left hb.2 hw',mul_le_mul_of_nonpos_left hb.1 hw'⟩
  next hw =>
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    push_cast
    have hw' : 0 ≤ (w:ℝ) := by exact_mod_cast le_of_not_gt hw
    exact ⟨mul_le_mul_of_nonneg_left hb.1 hw',mul_le_mul_of_nonneg_left hb.2 hw'⟩

/-- Fail closed if endpoint intervals overlap the target on the wrong side.
    The witness is a value enclosure, not yet a derivative enclosure. -/
def acceptLambertBracket (lower : Bool) (p l u : ℚ) (n : ℕ) : Bool :=
  match forwardBounds l n, forwardBounds u n with
  | some a, some b => if lower then
      decide (l ≤ u ∧ u ≤ -1 ∧ b.hi ≤ p ∧ p ≤ a.lo)
    else decide (l ≤ u ∧ -1 ≤ l ∧ a.hi ≤ p ∧ p ≤ b.lo)
  | _, _ => false

def branch (lower : Bool) (w : ℝ) : Prop := if lower then w ≤ -1 else -1 ≤ w

theorem accept_lambert_bracket_sound (lower : Bool) (p l u : ℚ) (n : ℕ)
    (ok : acceptLambertBracket lower p l u n = true) :
    ∃ w : ℝ, (l:ℝ) ≤ w ∧ w ≤ (u:ℝ) ∧ forward w = (p:ℝ) ∧ branch lower w ∧
      ∀ v : ℝ, branch lower v → forward v = (p:ℝ) → v = w := by
  unfold acceptLambertBracket at ok
  split at ok
  next a b ha hb =>
    have hl := forward_bounds_sound _ _ _ ha
    have hu := forward_bounds_sound _ _ _ hb
    have hc : Continuous forward := continuous_iff_continuousAt.mpr fun w => (forward_derivative w).continuousAt
    cases lower
    · simp only [Bool.false_eq_true,ite_false] at ok
      have h : l ≤ u ∧ -1 ≤ l ∧ a.hi ≤ p ∧ p ≤ b.lo := of_decide_eq_true ok
      have h1 : (l:ℝ) ≤ u := by exact_mod_cast h.1
      have h2 : (-1:ℝ) ≤ l := by exact_mod_cast h.2.1
      have hp1 : forward l ≤ (p:ℝ) := hl.2.trans (by exact_mod_cast h.2.2.1)
      have hp2 : (p:ℝ) ≤ forward u := (by exact_mod_cast h.2.2.2 : (p:ℝ) ≤ b.lo).trans hu.1
      obtain ⟨w,hw,he⟩ := intermediate_value_Icc h1 hc.continuousOn ⟨hp1,hp2⟩
      have hwb : -1 ≤ w := h2.trans hw.1
      refine ⟨w,hw.1,hw.2,he,hwb,?_⟩
      intro v hv hve
      exact principal_mono.injOn hv hwb (hve.trans he.symm)
    · simp only [ite_true] at ok
      have h : l ≤ u ∧ u ≤ -1 ∧ b.hi ≤ p ∧ p ≤ a.lo := of_decide_eq_true ok
      have h1 : (l:ℝ) ≤ u := by exact_mod_cast h.1
      have h2 : (u:ℝ) ≤ -1 := by exact_mod_cast h.2.1
      have hp1 : forward u ≤ (p:ℝ) := hu.2.trans (by exact_mod_cast h.2.2.1)
      have hp2 : (p:ℝ) ≤ forward l := (by exact_mod_cast h.2.2.2 : (p:ℝ) ≤ a.lo).trans hl.1
      obtain ⟨w,hw,he⟩ := intermediate_value_Icc' h1 hc.continuousOn ⟨hp1,hp2⟩
      have hwb : w ≤ -1 := hw.2.trans h2
      refine ⟨w,hw.1,hw.2,he,hwb,?_⟩
      intro v hv hve
      exact lower_anti.injOn hv hwb (hve.trans he.symm)
  next _ => contradiction

end AxiomADResearch.Round58NativeCertificates
