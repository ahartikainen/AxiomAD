import GeneralGammaCertificates

namespace AxiomADResearch.GeneralGammaDerivatives
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates
open GammaDerivativeCertificates LogGammaCertificate GeneralGammaCertificates
open Real Set Filter
open scoped BigOperators Topology

theorem lgamma_shift_identity (x : ℝ) (m : ℕ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    lgamma x = lgamma (x+m) - ∑ i ∈ Finset.range m, Real.log (x+i) := by
  have hprod := Finset.prod_ne_zero_iff.mpr hn
  have hnp := gamma_shift_nonpole x m hp hprod
  unfold lgamma
  rw [gamma_shift_product x m hprod,Real.log_mul hprod (Real.Gamma_ne_zero hnp),Real.log_prod hn]
  ring

theorem shift_guards_eventually (x : ℝ) (m : ℕ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    ∀ᶠ y : ℝ in 𝓝 x, 0 < y+m ∧ ∀ i ∈ Finset.range m, y+(i:ℝ) ≠ 0 := by
  have hpos : ∀ᶠ y : ℝ in 𝓝 x, 0 < y+m := continuousAt_const.eventually_lt
    (continuous_id.add continuous_const).continuousAt hp
  have hne : ∀ᶠ y : ℝ in 𝓝 x, ∀ i ∈ Finset.range m, y+(i:ℝ) ≠ 0 := by
    apply (Finset.eventually_all _).2
    intro i hi
    exact (continuous_id.add continuous_const).continuousAt.eventually_ne (hn i hi)
  exact hpos.and hne

theorem lgamma_shift_derivative (x : ℝ) (m : ℕ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    HasDerivAt lgamma (psi (x+m) - ∑ i ∈ Finset.range m, 1/(x+i)) x := by
  have h1 := (lgamma_differentiable (x+m) hp).hasDerivAt.comp x ((hasDerivAt_id x).add_const (m:ℝ))
  have h2 : HasDerivAt (fun y : ℝ => ∑ i ∈ Finset.range m, Real.log (y+i))
      (∑ i ∈ Finset.range m, 1/(x+i)) x := by
    apply HasDerivAt.fun_sum
    intro i hi
    have hd := (Real.hasDerivAt_log (hn i hi)).comp x ((hasDerivAt_id x).add_const (i:ℝ))
    simpa [Function.comp_def,one_div] using hd
  have hd := h1.sub h2
  have he : (fun y : ℝ => lgamma (y+m) - ∑ i ∈ Finset.range m, Real.log (y+i)) =ᶠ[𝓝 x] lgamma := by
    filter_upwards [shift_guards_eventually x m hp hn] with y hy
    exact (lgamma_shift_identity y m hy.1 hy.2).symm
  exact (by simpa [psi,Function.comp_def] using hd.congr_of_eventuallyEq he.symm)

theorem psi_shift_general (x : ℝ) (m : ℕ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    psi x = psi (x+m) - ∑ i ∈ Finset.range m, 1/(x+i) :=
  (lgamma_shift_derivative x m hp hn).deriv

theorem trigamma_shift_general (x : ℝ) (m : ℕ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    HasDerivAt psi (trigamma (x+m) + ∑ i ∈ Finset.range m, 1/(x+i)^2) x := by
  have h1 := (trigamma_derivative (x+m) hp).comp x ((hasDerivAt_id x).add_const (m:ℝ))
  have h2 : HasDerivAt (fun y : ℝ => ∑ i ∈ Finset.range m, 1/(y+i))
      (∑ i ∈ Finset.range m, -(1/(x+i)^2)) x := by
    apply HasDerivAt.fun_sum
    intro i hi
    have hd := ((hasDerivAt_id x).add_const (i:ℝ)).inv (hn i hi)
    convert hd using 1 <;> simp [one_div,neg_div]; rfl
  have hd := h1.sub h2
  have he : (fun y : ℝ => psi (y+m) - ∑ i ∈ Finset.range m, 1/(y+i)) =ᶠ[𝓝 x] psi := by
    filter_upwards [shift_guards_eventually x m hp hn] with y hy
    exact (psi_shift_general y m hy.1 hy.2).symm
  simpa [Function.comp_def,Finset.sum_neg_distrib,sub_neg_eq_add] using hd.congr_of_eventuallyEq he.symm

def psiShifted (x : ℚ) (m n order : ℕ) : Option Bounds :=
  if 0 < x+m ∧ rising x m ≠ 0 then
    (psiFull (x+m) n order).map (fun b => shift b (-reciprocalSum x m))
  else none

theorem psi_shifted_sound (x : ℚ) (m n order : ℕ) (b : Bounds)
    (h : psiShifted x m n order = some b) :
    (∀ j : ℕ, (x:ℝ) ≠ -(j:ℝ)) ∧ b.encloses (psi (x:ℝ)) := by
  unfold psiShifted at h
  split at h
  next hx =>
    cases ha : psiFull (x+m) n order <;> simp [ha] at h
    next a =>
      subst b
      have hp : 0 < (x:ℝ)+m := by exact_mod_cast hx.1
      have hr : (rising x m:ℝ) ≠ 0 := by exact_mod_cast hx.2
      have hprod : (∏ i ∈ Finset.range m, ((x:ℝ)+i)) ≠ 0 := by simpa [rising] using hr
      have hb := (psi_full_sound _ _ _ _ ha).2
      push_cast at hb
      have he := shift_sound a (-reciprocalSum x m) _ hb
      have hv := psi_shift_general (x:ℝ) m hp (Finset.prod_ne_zero_iff.mp hprod)
      refine ⟨gamma_shift_nonpole _ _ hp hprod,?_⟩
      rw [hv]
      simpa [reciprocalSum,sub_eq_add_neg,add_comm] using he
  next _ => contradiction

def trigammaShifted (x : ℚ) (m n : ℕ) : Option Bounds :=
  if 0 < x+m ∧ rising x m ≠ 0 then
    (trigammaFull (x+m) n).map (fun b => shift b (squareSum x m))
  else none

theorem trigamma_shifted_sound (x : ℚ) (m n : ℕ) (b : Bounds)
    (h : trigammaShifted x m n = some b) :
    (∀ j : ℕ, (x:ℝ) ≠ -(j:ℝ)) ∧ b.encloses (deriv psi (x:ℝ)) := by
  unfold trigammaShifted at h
  split at h
  next hx =>
    cases ha : trigammaFull (x+m) n <;> simp [ha] at h
    next a =>
      subst b
      have hp : 0 < (x:ℝ)+m := by exact_mod_cast hx.1
      have hr : (rising x m:ℝ) ≠ 0 := by exact_mod_cast hx.2
      have hprod : (∏ i ∈ Finset.range m, ((x:ℝ)+i)) ≠ 0 := by simpa [rising] using hr
      have hb := (trigamma_full_sound _ _ _ ha).2
      push_cast at hb
      have he := shift_sound a (squareSum x m) _ hb
      have hv := (trigamma_shift_general (x:ℝ) m hp (Finset.prod_ne_zero_iff.mp hprod)).deriv
      refine ⟨gamma_shift_nonpole _ _ hp hprod,?_⟩
      rw [hv]
      simpa [squareSum,add_comm] using he
  next _ => contradiction

end AxiomADResearch.GeneralGammaDerivatives
