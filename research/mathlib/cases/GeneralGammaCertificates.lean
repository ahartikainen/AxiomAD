import LogGammaCertificate
import SignedIntervalCertificates
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

namespace AxiomADResearch.GeneralGammaCertificates
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open GammaDerivativeCertificates LogGammaCertificate
open Real Set Filter
open scoped BigOperators Topology

/-- The nonzero product guard excludes every pole crossed by the shift. -/
theorem gamma_shift_product (x : ℝ) (m : ℕ)
    (h : (∏ i ∈ Finset.range m, (x+i)) ≠ 0) :
    Real.Gamma (x+m) = (∏ i ∈ Finset.range m, (x+i))*Real.Gamma x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ] at h ⊢
    have hp := left_ne_zero_of_mul h
    have hx := right_ne_zero_of_mul h
    rw [Nat.cast_succ,← add_assoc,Real.Gamma_add_one hx,ih hp]
    ring

theorem gamma_shift_nonpole (x : ℝ) (m : ℕ) (hp : 0 < x+m)
    (h : (∏ i ∈ Finset.range m, (x+i)) ≠ 0) : ∀ j : ℕ, x ≠ -(j:ℝ) := by
  intro j hj
  have hn := Real.Gamma_pos_of_pos hp
  rw [gamma_shift_product x m h,hj,Real.Gamma_neg_nat_eq_zero,mul_zero] at hn
  exact lt_irrefl _ hn

/-- Independent exact reflection identity away from its singularities. -/
theorem gamma_reflection (x : ℝ) (hx : x < 1) (hs : Real.sin (Real.pi*x) ≠ 0) :
    Real.Gamma x = Real.pi/(Real.sin (Real.pi*x)*Real.Gamma (1-x)) := by
  have hp : Real.Gamma (1-x) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have he := Real.Gamma_mul_Gamma_one_sub x
  apply (eq_div_iff (mul_ne_zero hs hp)).2
  calc
    Real.Gamma x * (Real.sin (Real.pi*x)*Real.Gamma (1-x)) =
        (Real.Gamma x * Real.Gamma (1-x))*Real.sin (Real.pi*x) := by ring
    _ = Real.pi := by rw [he]; field_simp

/-- Caller supplies a resource-bounded shift. The guard checks it and
    rejects poles, including Mathlib's totalized values at those poles. -/
def gammaShifted (x : ℚ) (m n order : ℕ) : Option Bounds :=
  if 0 < x+m ∧ rising x m ≠ 0 then do
    let b ← gammaFull (x+m) n order
    pure (scale b (1/rising x m))
  else none

theorem gamma_shifted_sound (x : ℚ) (m n order : ℕ) (b : Bounds)
    (h : gammaShifted x m n order = some b) :
    (∀ j : ℕ, (x:ℝ) ≠ -(j:ℝ)) ∧ b.encloses (Real.Gamma (x:ℝ)) := by
  unfold gammaShifted at h
  split at h
  next hx =>
    cases ha : gammaFull (x+m) n order <;> simp [ha] at h
    next a =>
      subst b
      have hp : 0 < (x:ℝ)+m := by exact_mod_cast hx.1
      have hr : (rising x m : ℝ) ≠ 0 := by exact_mod_cast hx.2
      have hprod : (∏ i ∈ Finset.range m, ((x:ℝ)+i)) ≠ 0 := by
        simpa [rising] using hr
      have he := gamma_shift_product (x:ℝ) m hprod
      have hb := (gamma_full_sound _ _ _ _ ha).2
      push_cast at hb
      have hv := scale_sound a (1/rising x m) _ hb
      push_cast at hv
      have hval : (1/(rising x m:ℝ))*Real.Gamma ((x:ℝ)+m) = Real.Gamma (x:ℝ) := by
        rw [he]
        have hcast : (rising x m:ℝ) = ∏ i ∈ Finset.range m, ((x:ℝ)+i) := by simp [rising]
        rw [← hcast]
        field_simp
      rw [hval] at hv
      exact ⟨gamma_shift_nonpole _ _ hp hprod,by simpa only [one_div] using hv⟩
  next _ => contradiction

/-- log Gamma in Stan and libm means log of the absolute value. Real.log
    already has that convention; the poles are explicitly rejected. -/
def lgammaShifted (x : ℚ) (m n order : ℕ) : Option Bounds :=
  if 0 < x+m ∧ rising x m ≠ 0 then do
    let a ← lgammaFull (x+m) n order
    let b ← logAuto |rising x m| order
    pure (add a (neg b))
  else none

theorem lgamma_shifted_sound (x : ℚ) (m n order : ℕ) (b : Bounds)
    (h : lgammaShifted x m n order = some b) :
    (∀ j : ℕ, (x:ℝ) ≠ -(j:ℝ)) ∧ b.encloses (lgamma (x:ℝ)) := by
  unfold lgammaShifted at h
  split at h
  next hx =>
    cases ha : lgammaFull (x+m) n order <;> simp [ha] at h
    next a =>
      cases hd : logAuto |rising x m| order <;> simp [hd] at h
      next d =>
        subst b
        have hp : 0 < (x:ℝ)+m := by exact_mod_cast hx.1
        have hr : (rising x m : ℝ) ≠ 0 := by exact_mod_cast hx.2
        have hprod : (∏ i ∈ Finset.range m, ((x:ℝ)+i)) ≠ 0 := by simpa [rising] using hr
        have hn := gamma_shift_nonpole _ _ hp hprod
        have he := gamma_shift_product (x:ℝ) m hprod
        have hcast : (rising x m:ℝ) = ∏ i ∈ Finset.range m, ((x:ℝ)+i) := by simp [rising]
        rw [← hcast] at he
        have hb := (lgamma_full_sound _ _ _ _ ha).2
        push_cast at hb
        have hd' := (log_auto_sound _ _ _ hd).2
        rw [Rat.cast_abs,Real.log_abs] at hd'
        have hv := add_sound _ _ _ _ hb (neg_sound _ _ hd')
        have hval : lgamma ((x:ℝ)+m) + -Real.log (rising x m:ℝ) = lgamma (x:ℝ) := by
          unfold lgamma
          rw [he,Real.log_mul hr (Real.Gamma_ne_zero hn)]
          ring
        rw [hval] at hv
        exact ⟨hn,hv⟩
  next _ => contradiction

end AxiomADResearch.GeneralGammaCertificates
