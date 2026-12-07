import HigherPolygamma
import NormalizedShapeMoments
import ScalarJetPrimitives

namespace AxiomADResearch.GammaFamilyJets
open HigherPolygamma GammaDerivativeCertificates GeneralGammaDerivatives GeneralGammaCertificates LogGammaCertificate
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open ScalarJetAlgebra ScalarJetPrimitives NormalizedShapeMoments Real Filter Set
open scoped BigOperators Topology
set_option maxHeartbeats 1500000

/-- The order-k derivative of actual digamma, not an independently postulated
    special function. The order zero case is digamma itself. -/
noncomputable def polyActual : ℕ → ℝ → ℝ
  | 0 => psi
  | k+1 => deriv (polyActual k)

theorem poly_actual_one (x : ℝ) (hx : 0 < x) : polyActual 1 x = poly 1 x := by
  rw [poly_one]
  exact (trigamma_derivative x hx).deriv

theorem poly_actual_positive (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 0 < x) :
    polyActual k x = poly k x := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k; exact poly_actual_one x hx
    have he : polyActual k =ᶠ[𝓝 x] poly k := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih (by omega) y hy
    change deriv (polyActual k) x = _
    rw [he.deriv_eq, (poly_derivative k x (by omega) hx).deriv]

/-- The shift correction uses integer reciprocal powers, valid on both
    signs of the real nonpole domain. -/
noncomputable def shiftedPoly (k m : ℕ) (x : ℝ) : ℝ :=
  poly k (x+m) + (-1:ℝ)^(k+1)*(k.factorial:ℝ)*(∑ i ∈ Finset.range m, 1/(x+i)^(k+1))

theorem reciprocal_power_derivative (p : ℕ) (x c : ℝ) (hx : x+c ≠ 0) :
    HasDerivAt (fun y : ℝ => 1/(y+c)^p) (-(p:ℝ)*(1/(x+c)^(p+1))) x := by
  have h := (hasDerivAt_zpow (-(p:ℤ)) (x+c) (Or.inl hx)).comp x ((hasDerivAt_id x).add_const c)
  have he : (fun y : ℝ => y^(-(p:ℤ))) ∘ (fun y => id y+c) = fun y : ℝ => 1/(y+c)^p := by
    funext y; simp [zpow_neg,one_div]
  rw [he] at h
  apply h.congr_deriv
  rw [show -(p:ℤ)-1 = -((p+1:ℕ):ℤ) by push_cast; ring]
  simp only [Int.cast_neg,Int.cast_natCast,zpow_neg,zpow_natCast,one_div,mul_one]

theorem shifted_poly_derivative (k m : ℕ) (x : ℝ) (hk : 1 ≤ k) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    HasDerivAt (shiftedPoly k m) (shiftedPoly (k+1) m x) x := by
  have h1 := (poly_derivative k (x+m) hk hp).comp x ((hasDerivAt_id x).add_const (m:ℝ))
  have h2 : HasDerivAt (fun y : ℝ => ∑ i ∈ Finset.range m, 1/(y+i)^(k+1))
      (∑ i ∈ Finset.range m, -((k+1:ℕ):ℝ)*(1/(x+i)^(k+1+1))) x := by
    apply HasDerivAt.fun_sum
    intro i hi
    exact reciprocal_power_derivative (k+1) x i (hn i hi)
  have h := h1.add (h2.const_mul ((-1:ℝ)^(k+1)*(k.factorial:ℝ)))
  convert h using 1
  · rfl
  · simp only [shiftedPoly,Nat.factorial_succ,Nat.cast_mul,mul_one,← Finset.mul_sum]
    rw [pow_succ (-1:ℝ) (k+1)]
    ring

theorem poly_actual_shifted (k m : ℕ) (x : ℝ) (hk : 1 ≤ k) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) : polyActual k x = shiftedPoly k m x := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      simpa [polyActual,shiftedPoly,poly_one] using (trigamma_shift_general x m hp hn).deriv
    have he : polyActual k =ᶠ[𝓝 x] shiftedPoly k m := by
      filter_upwards [shift_guards_eventually x m hp hn] with y hy
      exact ih y (by omega) hy.1 hy.2
    change deriv (polyActual k) x = _
    rw [he.deriv_eq,(shifted_poly_derivative k m x (by omega) hp hn).deriv]

theorem poly_actual_derivative (k m : ℕ) (x : ℝ) (hk : 1 ≤ k) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    HasDerivAt (polyActual k) (polyActual (k+1) x) x := by
  rw [poly_actual_shifted (k+1) m x (by omega) hp hn]
  apply (shifted_poly_derivative k m x hk hp hn).congr_of_eventuallyEq
  filter_upwards [shift_guards_eventually x m hp hn] with y hy
  exact poly_actual_shifted k m y hk hy.1 hy.2

/-- Convert the checked rational shift guard into the real neighborhood domain. -/
theorem rational_shift_guard (x : ℚ) (m : ℕ) (h : 0 < x+m ∧ rising x m ≠ 0) :
    0 < (x:ℝ)+m ∧ ∀ i ∈ Finset.range m, (x:ℝ)+(i:ℝ) ≠ 0 := by
  have hr : (rising x m:ℝ) ≠ 0 := by exact_mod_cast h.2
  exact ⟨by exact_mod_cast h.1,Finset.prod_ne_zero_iff.mp (by simpa [rising] using hr)⟩

def polyShiftedFull (k m : ℕ) (x : ℚ) (n : ℕ) : Option Bounds :=
  if 0 < x+m ∧ rising x m ≠ 0 then do
    let b ← polyFull k (x+m) n
    pure (shift b ((-1:ℚ)^(k+1)*(k.factorial:ℚ)*(∑ i ∈ Finset.range m, 1/(x+i)^(k+1))))
  else none

theorem poly_shifted_full_sound (k m : ℕ) (x : ℚ) (n : ℕ) (b : Bounds)
    (h : polyShiftedFull k m x n = some b) : 1 ≤ k ∧ b.encloses (polyActual k (x:ℝ)) := by
  unfold polyShiftedFull at h
  split at h
  next hx =>
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    obtain ⟨hk,_,he⟩ := poly_full_sound _ _ _ _ hv
    obtain ⟨hp,hn⟩ := rational_shift_guard x m hx
    rw [poly_actual_shifted k m _ hk hp hn]
    have hb := shift_sound v ((-1:ℚ)^(k+1)*(k.factorial:ℚ)*(∑ i ∈ Finset.range m, 1/(x+i)^(k+1))) _ he
    exact ⟨hk,by simpa [shiftedPoly,add_comm] using hb⟩
  next _ => contradiction

/-- Actual derivatives of log-absolute-gamma at any guarded nonpole point. -/
theorem lgamma_actual_jet (m : ℕ) (x : ℝ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    IsJet lgamma x ⟨lgamma x,psi x,polyActual 1 x⟩ := by
  have hnear := shift_guards_eventually x m hp hn
  refine ⟨rfl,?_,?_,?_⟩
  · have h := lgamma_shift_derivative x m hp hn
    rwa [← psi_shift_general x m hp hn] at h
  · have h := trigamma_shift_general x m hp hn
    change HasDerivAt psi (polyActual 1 x) x
    rw [polyActual,polyActual,h.deriv]
    exact h
  · exact hnear.mono fun y hy => (lgamma_shift_derivative y m hy.1 hy.2).differentiableAt

theorem psi_actual_jet (m : ℕ) (x : ℝ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    IsJet psi x ⟨psi x,polyActual 1 x,polyActual 2 x⟩ := by
  apply jet_of_field psi (polyActual 1)
  · filter_upwards [shift_guards_eventually x m hp hn] with y hy
    have h := trigamma_shift_general y m hy.1 hy.2
    simpa only [polyActual,h.deriv] using h
  · exact poly_actual_derivative 1 m x (by decide) hp hn

theorem poly_actual_jet (k m : ℕ) (x : ℝ) (hk : 1 ≤ k) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    IsJet (polyActual k) x ⟨polyActual k x,polyActual (k+1) x,polyActual (k+2) x⟩ := by
  apply jet_of_field (polyActual k) (polyActual (k+1))
  · exact (shift_guards_eventually x m hp hn).mono fun y hy => poly_actual_derivative k m y hk hy.1 hy.2
  · exact poly_actual_derivative (k+1) m x (by omega) hp hn

theorem gamma_actual_first (m : ℕ) (x : ℝ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) : HasDerivAt Real.Gamma (Real.Gamma x*psi x) x := by
  have hnp := gamma_shift_nonpole x m hp (Finset.prod_ne_zero_iff.mpr hn)
  have hg := (Real.differentiableAt_Gamma hnp).hasDerivAt
  have hl := (hg.log (Real.Gamma_ne_zero hnp)).deriv
  change psi x = _ at hl
  rw [hl,mul_div_cancel₀ _ (Real.Gamma_ne_zero hnp).symm.symm]
  exact hg

theorem gamma_actual_jet (m : ℕ) (x : ℝ) (hp : 0 < x+m)
    (hn : ∀ i ∈ Finset.range m, x+(i:ℝ) ≠ 0) :
    IsJet Real.Gamma x ⟨Real.Gamma x,Real.Gamma x*psi x,Real.Gamma x*(psi x^2+polyActual 1 x)⟩ := by
  apply jet_of_field Real.Gamma (fun y => Real.Gamma y*psi y)
  · exact (shift_guards_eventually x m hp hn).mono fun y hy => gamma_actual_first m y hy.1 hy.2
  · convert (gamma_actual_first m x hp hn).mul (psi_actual_jet m x hp hn).first_deriv using 1
    ring

/-- Log-gamma, digamma and arbitrary higher polygamma certificates use the
    same shift and reciprocal-power tail. All argument points are rational. -/
def lgammaJet (x : ℚ) (m n order : ℕ) : Option (ScalarJet Bounds) :=
  if 0 < x+m ∧ rising x m ≠ 0 then do
    let v ← lgammaShifted x m n order
    let d ← psiShifted x m n order
    let h ← polyShiftedFull 1 m x n
    pure ⟨v,d,h⟩
  else none

theorem lgamma_jet_sound (x : ℚ) (m n order : ℕ) (b : ScalarJet Bounds)
    (h : lgammaJet x m n order = some b) :
    ∃ j, IsJet lgamma (x:ℝ) j ∧ b.encloses j := by
  unfold lgammaJet at h
  split at h
  next hx =>
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    obtain ⟨hp,hn⟩ := rational_shift_guard x m hx
    exact ⟨_,lgamma_actual_jet m _ hp hn,(lgamma_shifted_sound _ _ _ _ _ hv).2,
      (psi_shifted_sound _ _ _ _ _ hd).2,(poly_shifted_full_sound _ _ _ _ _ hq).2⟩
  next _ => contradiction

def digammaJet (x : ℚ) (m n order : ℕ) : Option (ScalarJet Bounds) :=
  if 0 < x+m ∧ rising x m ≠ 0 then do
    let v ← psiShifted x m n order
    let d ← polyShiftedFull 1 m x n
    let h ← polyShiftedFull 2 m x n
    pure ⟨v,d,h⟩
  else none

theorem digamma_jet_sound (x : ℚ) (m n order : ℕ) (b : ScalarJet Bounds)
    (h : digammaJet x m n order = some b) :
    ∃ j, IsJet psi (x:ℝ) j ∧ b.encloses j := by
  unfold digammaJet at h
  split at h
  next hx =>
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    obtain ⟨hp,hn⟩ := rational_shift_guard x m hx
    exact ⟨_,psi_actual_jet m _ hp hn,(psi_shifted_sound _ _ _ _ _ hv).2,
      (poly_shifted_full_sound _ _ _ _ _ hd).2,(poly_shifted_full_sound _ _ _ _ _ hq).2⟩
  next _ => contradiction

def polygammaJet (k m : ℕ) (x : ℚ) (n : ℕ) : Option (ScalarJet Bounds) :=
  if 1 ≤ k ∧ 0 < x+m ∧ rising x m ≠ 0 then do
    let v ← polyShiftedFull k m x n
    let d ← polyShiftedFull (k+1) m x n
    let h ← polyShiftedFull (k+2) m x n
    pure ⟨v,d,h⟩
  else none

theorem polygamma_jet_sound (k m : ℕ) (x : ℚ) (n : ℕ) (b : ScalarJet Bounds)
    (h : polygammaJet k m x n = some b) :
    ∃ j, IsJet (polyActual k) (x:ℝ) j ∧ b.encloses j := by
  unfold polygammaJet at h
  split at h
  next hx =>
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    obtain ⟨hp,hn⟩ := rational_shift_guard x m hx.2
    exact ⟨_,poly_actual_jet k m _ hx.1 hp hn,(poly_shifted_full_sound _ _ _ _ _ hv).2,
      (poly_shifted_full_sound _ _ _ _ _ hd).2,(poly_shifted_full_sound _ _ _ _ _ hq).2⟩
  next _ => contradiction

def gammaJet (x : ℚ) (m n order : ℕ) : Option (ScalarJet Bounds) :=
  if 0 < x+m ∧ rising x m ≠ 0 then do
    let v ← gammaShifted x m n order
    let d ← psiShifted x m n order
    let h ← polyShiftedFull 1 m x n
    pure ⟨v,product v d,product v (add (squareBounds d) h)⟩
  else none

theorem gamma_jet_sound (x : ℚ) (m n order : ℕ) (b : ScalarJet Bounds)
    (h : gammaJet x m n order = some b) :
    ∃ j, IsJet Real.Gamma (x:ℝ) j ∧ b.encloses j := by
  unfold gammaJet at h
  split at h
  next hx =>
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    obtain ⟨hp,hn⟩ := rational_shift_guard x m hx
    have ev := (gamma_shifted_sound _ _ _ _ _ hv).2
    have ed := (psi_shifted_sound _ _ _ _ _ hd).2
    have eq := (poly_shifted_full_sound _ _ _ _ _ hq).2
    exact ⟨_,gamma_actual_jet m _ hp hn,ev,product_sound _ _ _ _ ev ed,
      product_sound _ _ _ _ ev (add_sound _ _ _ _ (square_bounds_sound _ _ ed) eq)⟩
  next _ => contradiction

end AxiomADResearch.GammaFamilyJets
