import GammaDerivativeCertificates

namespace AxiomADResearch.LogGammaCertificate
open Real Set
open scoped BigOperators
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates GammaDerivativeCertificates

theorem lgamma_shift (x : ℝ) (hx : 0 < x) (m : ℕ) :
    lgamma (x+m) = lgamma x + ∑ i ∈ Finset.range m, Real.log (x+i) :=
  Real.BohrMollerup.f_add_nat_eq (fun hy => lgamma_step _ hy) hx m

theorem gamma_seq_bounds (x : ℝ) (n : ℕ) (hx : 0 < x) (h1 : x ≤ 1) (hn : 0 < n) :
    Real.BohrMollerup.logGammaSeq x n ≤ lgamma x ∧
      lgamma x ≤ Real.BohrMollerup.logGammaSeq x n + x/n := by
  have hzero : lgamma 1 = 0 := by simp [lgamma]
  have he : ∀ {y : ℝ}, 0 < y → lgamma (y+1) = lgamma y + Real.log y := fun hy => lgamma_step _ hy
  have hconv : ConvexOn ℝ (Ioi 0) lgamma := Real.convexOn_log_Gamma
  have hl := Real.BohrMollerup.ge_logGammaSeq hconv (@he) hx hn.ne'
  have hu := Real.BohrMollerup.le_logGammaSeq hconv (@he) hx h1 n
  rw [hzero,zero_add] at hl hu
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ)+1)/n by positivity)
  rw [Real.log_div (by positivity) hnp.ne'] at hlog
  have hratio : ((n : ℝ)+1)/n-1 = 1/n := by field_simp; ring
  rw [hratio] at hlog
  have hh := mul_le_mul_of_nonneg_left hlog hx.le
  refine ⟨hl,?_⟩
  linarith only [hu,hh,show x*(1/(n : ℝ)) = x/n by ring]

def rising (x : ℚ) (n : ℕ) : ℚ := ∏ i ∈ Finset.range n, (x+i)

theorem rising_pos (x : ℚ) (hx : 0 < x) (n : ℕ) : 0 < rising x n := by
  unfold rising
  apply Finset.prod_pos
  intro i _
  positivity

theorem log_rising (x : ℚ) (hx : 0 < x) (n : ℕ) :
    Real.log (rising x n : ℝ) = ∑ i ∈ Finset.range n, Real.log ((x : ℝ)+i) := by
  unfold rising
  push_cast
  apply Real.log_prod
  intro i _
  have : 0 < (x : ℝ) := by exact_mod_cast hx
  positivity

/-- Split x into r+m with r in (0,1]. This handles integer boundaries
    without selecting a singular base point. The reference cost is linear
    in m+n, so callers should impose their own resource budget. -/
def gammaShift (x : ℚ) : ℕ := ⌈x-1⌉₊

theorem gamma_shift_range (x : ℚ) (hx : 0 < x) :
    0 < x-gammaShift x ∧ x-gammaShift x ≤ 1 := by
  unfold gammaShift
  constructor
  · by_cases h : 0 ≤ x-1
    · have hlt := Nat.ceil_lt_add_one h
      linarith
    · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge h),Nat.cast_zero,sub_zero]
      exact hx
  · have h := Nat.le_ceil (x-1)
    linarith

/-- Single exact rational product ratio combines the recurrence and the
    Euler product before the logarithm is evaluated. -/
def gammaRatio (r : ℚ) (m n : ℕ) : ℚ :=
  (n.factorial : ℚ)*rising r m/rising r (n+1)

theorem gamma_ratio_log (r : ℚ) (m n : ℕ) (hr : 0 < r) :
    Real.log (gammaRatio r m n : ℝ) = Real.log (n.factorial : ℝ) +
      (∑ i ∈ Finset.range m, Real.log ((r : ℝ)+i)) -
      ∑ i ∈ Finset.range (n+1), Real.log ((r : ℝ)+i) := by
  have hp (k : ℕ) : 0 < (rising r k : ℝ) := by exact_mod_cast rising_pos r hr k
  unfold gammaRatio
  push_cast
  have hf : 0 < (n.factorial : ℝ) := by positivity
  rw [Real.log_div (mul_pos hf (hp m)).ne' (hp _).ne',Real.log_mul hf.ne' (hp _).ne',log_rising r hr m,log_rising r hr (n+1)]

/-- A convergent enclosure for log-Gamma on its positive statistical
    domain. The interval width includes the explicit r/n Euler bound. -/
def lgammaFull (x : ℚ) (n order : ℕ) : Option Bounds :=
  if 0 < x ∧ 0 < n then do
    let m := gammaShift x
    let r := x-m
    let a ← logAuto n order
    let b ← logAuto (gammaRatio r m n) order
    let c := add (scale a r) b
    pure ⟨c.lo,c.hi+r/n⟩
  else none

theorem lgamma_full_sound (x : ℚ) (n order : ℕ) (b : Bounds) (h : lgammaFull x n order = some b) :
    0 < x ∧ b.encloses (lgamma (x : ℝ)) := by
  unfold lgammaFull at h
  split at h
  next hx =>
    let m := gammaShift x
    let r := x-m
    change (do
      let a ← logAuto (n : ℚ) order
      let b ← logAuto (gammaRatio r m n) order
      let c := add (scale a r) b
      pure (⟨c.lo,c.hi+r/n⟩ : Bounds)) = some b at h
    cases ha : logAuto (n : ℚ) order <;> simp [ha] at h
    next a =>
      cases hc : logAuto (gammaRatio r m n) order <;> simp [hc] at h
      next c =>
        subst b
        have hr : 0 < r ∧ r ≤ 1 := gamma_shift_range x hx.1
        have hr' : 0 < (r : ℝ) := by exact_mod_cast hr.1
        have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr.2
        have he := gamma_seq_bounds (r : ℝ) n hr' hr1 hx.2
        have hs := lgamma_shift (r : ℝ) hr' m
        have hxid : (r : ℝ)+(m : ℝ) = (x : ℝ) := by dsimp [r]; push_cast; ring
        rw [hxid] at hs
        have hlog := (log_auto_sound _ _ _ ha).2
        push_cast at hlog
        have hb := (log_auto_sound _ _ _ hc).2
        rw [gamma_ratio_log r m n hr.1] at hb
        have hcb := add_sound (scale a r) c _ _ (scale_sound a r _ hlog) hb
        unfold Real.BohrMollerup.logGammaSeq at he
        refine ⟨hx.1,?_⟩
        unfold Bounds.encloses at hcb ⊢
        dsimp only
        push_cast
        constructor <;> linarith only [hcb.1,hcb.2,he.1,he.2,hs]
  next _ => contradiction

def gammaFull (x : ℚ) (n order : ℕ) : Option Bounds := do
  let a ← lgammaFull x n order
  expInterval a order

theorem gamma_full_sound (x : ℚ) (n order : ℕ) (b : Bounds) (h : gammaFull x n order = some b) :
    0 < x ∧ b.encloses (Real.Gamma (x : ℝ)) := by
  unfold gammaFull at h
  cases ha : lgammaFull x n order <;> simp [ha] at h
  next a =>
    obtain ⟨hp,he⟩ := lgamma_full_sound _ _ _ _ ha
    have hb := exp_interval_sound a b _ order he h
    have hp' : 0 < (x : ℝ) := by exact_mod_cast hp
    rw [lgamma,Real.exp_log (Real.Gamma_pos_of_pos hp')] at hb
    exact ⟨hp,hb⟩

end AxiomADResearch.LogGammaCertificate
