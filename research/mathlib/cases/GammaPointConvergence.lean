module
public import GammaIntervalReference
public import AdaptiveGrid
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace AxiomADResearch.GammaPointConvergence
open GammaIntervalReference GammaCalculusReference RationalLogBounds RationalQuadrature IntervalConvergence AdaptiveGrid ScalarJetReference Filter Set
open scoped Topology BigOperators
set_option maxHeartbeats 1500000

/-- The arithmetic precision need not grow at the same rate as the Euler
    cutoff. For any finite family of positive log arguments depending on the
    cutoff, choose a common precision with all widths at most 1/(n+2).
    This is a proof of existence, not an executable choice operation. -/
theorem common_log_precision (q : ℕ → Fin k → ℚ) (hq : ∀ n i, 0 < q n i) :
    ∃ p : ℕ → ℕ, (∀ n, n ≤ p n) ∧
      ∀ n i, width (logPoint (q n i) (p n)) ≤ 1/(n+2:ℚ) := by
  have h (n : ℕ) : ∃ p : ℕ, n ≤ p ∧ ∀ i, width (logPoint (q n i) p) ≤ 1/(n+2:ℚ) := by
    have he : ∀ᶠ p in atTop, ∀ i : Fin k, width (logPoint (q n i) p) ≤ 1/(n+2:ℚ) := by
      rw [eventually_all]
      intro i
      have ht := tight_width atTop _ _ (log_point_tight (q n i) (hq n i))
      filter_upwards [ht.eventually (Iio_mem_nhds (show (0:ℝ) < 1/((n:ℝ)+2) by positivity))] with p hp
      apply (Rat.cast_le (K := ℝ)).mp
      push_cast
      exact hp.le
    obtain ⟨p,hp⟩ := (he.and (eventually_ge_atTop n)).exists
    exact ⟨p,hp.2,hp.1⟩
  choose p hp hwidth using h
  exact ⟨p,hp,hwidth⟩

theorem reciprocal_cutoff_limit : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
  simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ (1:ℝ) (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop))

theorem log_gamma_width (x : ℚ) (n order : ℕ) (hx : 0 < x)
    (h1 : width (logPoint n order) ≤ (1:ℚ)/(n+1))
    (h2 : width (logPoint (gammaRatio (x-gammaShift x) (gammaShift x) n) order) ≤ (1:ℚ)/(n+1))
    (hn : 0 < n) : width (lgammaPoint x n order) ≤ 2/(n+1:ℚ)+1/n := by
  have hr := gamma_shift_range x hx
  have hnq : 0 < (n:ℚ) := by exact_mod_cast hn
  let r := x-gammaShift x
  have hw : 0 ≤ width (logPoint n order) := width_nonneg _ _ (log_point_sound n order hnq)
  have hscale : width (scale r (logPoint n order)) = r*width (logPoint n order) := by
    have hlo : (logPoint n order).lo ≤ (logPoint n order).hi := sub_nonneg.mp hw
    have hmul := mul_le_mul_of_nonneg_left hlo (show 0 ≤ r from hr.1.le)
    simp [scale,product,point,width,min_eq_left hmul,max_eq_right hmul]
    ring
  have he : width (lgammaPoint x n order) = width (scale r (logPoint n order)) +
      width (logPoint (gammaRatio r (gammaShift x) n) order) + r/n := by
    simp [lgammaPoint,r,width,plus]
    ring
  rw [he,hscale]
  have h3 : r*width (logPoint n order) ≤ width (logPoint n order) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr.2 hw
  have h4 : r/(n:ℚ) ≤ 1/n := div_le_div_of_nonneg_right hr.2 hnq.le
  change width (logPoint (gammaRatio r (gammaShift x) n) order) ≤ 1/(n+1:ℚ) at h2
  calc
    _ ≤ 1/(n+1:ℚ)+1/(n+1:ℚ)+1/n := add_le_add (add_le_add (h3.trans h1) h2) h4
    _ = _ := by ring

theorem psi_width_bound (x : ℚ) (n order : ℕ) (hx : 0 < x) (hn : 0 < n)
    (hl : width (logPoint (x+n-1) order) ≤ 1/(n+1:ℚ))
    (hu : width (logPoint (x+n) order) ≤ 1/(n+1:ℚ)) :
    (width (psiPoint x n order):ℝ) ≤ 2/((n:ℝ)+1)+1/((x:ℝ)+n-1) := by
  have hnr : (1:ℚ) ≤ n := by exact_mod_cast hn
  have hlp : 0 < x+n-1 := by linarith
  have hup : 0 < x+n := by positivity
  have hL := log_point_sound _ order hlp
  have hU := log_point_sound _ order hup
  have hLR := (Rat.cast_le (K := ℝ)).mpr hl
  have hUR := (Rat.cast_le (K := ℝ)).mpr hu
  unfold width at hLR hUR
  unfold Encloses at hL hU
  push_cast at hLR hUR hL hU
  have hpos : 0 < (x:ℝ)+n-1 := by exact_mod_cast hlp
  have hd : Real.log ((x:ℝ)+n)-Real.log ((x:ℝ)+n-1) ≤ 1/((x:ℝ)+n-1) := by
    rw [← Real.log_div (by positivity) hpos.ne']
    have he := Real.log_le_sub_one_of_pos (div_pos (show 0 < (x:ℝ)+n by positivity) hpos)
    convert he using 1
    field_simp [hpos.ne']
    ring
  unfold width psiPoint
  push_cast
  rw [show (2:ℝ)/((n:ℝ)+1) = 1/((n:ℝ)+1)+1/((n:ℝ)+1) by ring]
  linarith only [hL.1,hL.2,hU.1,hU.2,hLR,hUR,hd]

theorem power_width_limit (p : ℕ) (x : ℚ) (hp : 2 ≤ p) (hx : 0 < x) :
    Tendsto (fun n : ℕ => (width (powerPoint p x (n+1)):ℝ)) atTop (𝓝 0) := by
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have ht : Tendsto (fun n : ℕ => (x:ℝ)+n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => 1/((x:ℝ)+n)) atTop (𝓝 0) := by simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  apply squeeze_zero' _ _ hi
  · exact Eventually.of_forall fun n => by exact_mod_cast width_nonneg _ _ (power_point_sound p x (n+1) hp hx (by omega))
  · exact Eventually.of_forall fun n => by
      unfold width powerPoint
      push_cast
      have hn0 : 0 ≤ (n:ℝ) := by positivity
      have hbase : 1 ≤ (x:ℝ)+(n:ℝ)+1 := by linarith
      have hpow : 1 ≤ ((x:ℝ)+((n:ℝ)+1))^(p-2) := one_le_pow₀ (by linarith)
      have hn : 0 < (x:ℝ)+n := by positivity
      have hle : 1/((x:ℝ)+((n:ℝ)+1))^(p-2) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]; simpa using hpow
      have he := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 1/((x:ℝ)+n))
      simp only [one_mul] at he
      convert he using 1; ring


theorem reciprocal_shift_limit (c : ℝ) :
    Tendsto (fun n : ℕ => 1/(c+n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => c+(n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  simpa [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp ht

/-- Simultaneous convergence for actual round-32 positive point algorithms.
    Precision is chosen independently of the cutoff (in particular the
    factorial ratio is not assumed to be uniformly bounded). -/
theorem positive_point_tight (x : ℚ) (hx : 0 < x) :
    ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧
      Tight atTop (fun n => lgammaPoint x (n+1) (p n)) (lgamma x) ∧
      Tight atTop (fun n => psiPoint x (n+1) (p n)) (psi x) := by
  let r := x-gammaShift x
  have hr := gamma_shift_range x hx
  let q : ℕ → Fin 4 → ℚ := fun n i =>
    if i=0 then (n:ℚ)+1 else if i=1 then gammaRatio r (gammaShift x) (n+1)
    else if i=2 then x+n else x+n+1
  have hq : ∀ n i, 0 < q n i := by
    intro n i
    fin_cases i <;> simp [q]
    · positivity
    · unfold gammaRatio
      exact div_pos (mul_pos (by positivity) (rising_pos r hr.1 _)) (rising_pos r hr.1 _)
    · positivity
    · positivity
  obtain ⟨p,hp,hw⟩ := common_log_precision q hq
  have hpt : Tendsto p atTop atTop := tendsto_atTop_atTop.mpr fun k => ⟨k,fun n hn => hn.trans (hp n)⟩
  refine ⟨p,hpt,?_,?_⟩
  · apply tight_of_width atTop _ (fun _ => lgamma x) _ tendsto_const_nhds
    · exact Eventually.of_forall fun n => lgamma_point_sound x (n+1) (p n) hx (by omega)
    · have hlim : Tendsto (fun n : ℕ => 2/((n:ℝ)+2)+1/((n:ℝ)+1)) atTop (𝓝 0) := by
        have h := (reciprocal_shift_limit 2).const_mul (2:ℝ)
        have h' := h.add (reciprocal_shift_limit 1)
        convert h' using 1
        · funext n; ring
        · ring
      apply squeeze_zero' _ _ hlim
      · exact Eventually.of_forall fun n => by exact_mod_cast width_nonneg _ _ (lgamma_point_sound x (n+1) (p n) hx (by omega))
      · exact Eventually.of_forall fun n => by
          have h1 := hw n 0
          have h2 := hw n 1
          simp [q,r] at h1 h2
          have h := log_gamma_width x (n+1) (p n) hx (by simpa only [Nat.cast_succ, add_assoc, one_div, show (1:ℚ)+1=2 by norm_num] using h1)
            (by simpa only [Nat.cast_succ, add_assoc, one_div, show (1:ℚ)+1=2 by norm_num] using h2) (by omega)
          have h' := (Rat.cast_le (K := ℝ)).mpr h
          push_cast at h'
          convert h' using 1; ring
  · apply tight_of_width atTop _ (fun _ => psi x) _ tendsto_const_nhds
    · exact Eventually.of_forall fun n => psi_point_sound x (n+1) (p n) hx (by omega)
    · have hlim : Tendsto (fun n : ℕ => 2/((n:ℝ)+2)+1/((x:ℝ)+n)) atTop (𝓝 0) := by
        have h' := ((reciprocal_shift_limit 2).const_mul (2:ℝ)).add (reciprocal_shift_limit (x:ℝ))
        convert h' using 1
        · funext n; ring
        · ring
      apply squeeze_zero' _ _ hlim
      · exact Eventually.of_forall fun n => by exact_mod_cast width_nonneg _ _ (psi_point_sound x (n+1) (p n) hx (by omega))
      · exact Eventually.of_forall fun n => by
          have h1 := hw n 2
          have h2 := hw n 3
          simp [q] at h1 h2
          have h := psi_width_bound x (n+1) (p n) hx (by omega)
            (by convert h1 using 1 <;> push_cast <;> ring)
            (by convert h2 using 1 <;> push_cast <;> ring)
          convert h using 1; push_cast; ring

theorem power_point_tight (p : ℕ) (x : ℚ) (hp : 2 ≤ p) (hx : 0 < x) :
    Tight atTop (fun n => powerPoint p x (n+1)) (powerSeries p x) := by
  exact tight_of_width atTop _ (fun _ => powerSeries p x) _ tendsto_const_nhds
    (Eventually.of_forall fun n => power_point_sound p x (n+1) hp hx (by omega)) (power_width_limit p x hp hx)

theorem plus_points (a b : ℚ) : plus (point a) (point b) = point (a+b) := rfl

theorem product_points (a b : ℚ) : product (point a) (point b) = point (a*b) := by
  simp [product,point]

theorem product_zero (a : Interval) : product a (point 0) = point 0 := by
  simp [product,point]

theorem lgamma_positive_point (x : ℚ) (n p : ℕ) : lgammaPositive (point x) n p = lgammaPoint x n p := by
  unfold lgammaPositive
  simp only [point,sub_self]
  change plus (lgammaPoint x n p) (product (psiPositive (point x) n p) (point 0)) = _
  rw [product_zero]
  cases lgammaPoint x n p
  simp [plus,point]

theorem poly_positive_point_tight (k : ℕ) (x : ℚ) (hk : 1 ≤ k) (hx : 0 < x) :
    Tight atTop (fun n => polyPositive k (point x) (n+1)) (poly k x) := by
  have ht := scale_tight atTop ((-1:ℚ)^(k+1)*(k.factorial:ℚ)) _ _ (power_point_tight (k+1) x (by omega) hx)
  simpa [polyPositive,powerPositive,point,poly] using ht

/-- Bounds for all positive point jets, using one common precision sequence.
    `Tight` asserts endpoint convergence; soundness follows from the existing
    GammaIntervalReference theorems for these same intervals. -/
theorem positive_gamma_jet_tight (x : ℚ) (hx : 0 < x) :
    ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧
      Tight atTop (fun n => expInterval (lgammaPositive (point x) (n+1) (p n)) (p n)) (Real.Gamma x) ∧
      Tight atTop (fun n => psiPositive (point x) (n+1) (p n)) (psi x) ∧
      ∀ k ≥ 1, Tight atTop (fun n => polyPositive k (point x) (n+1)) (poly k x) := by
  obtain ⟨p,hp,hl,hd⟩ := positive_point_tight x hx
  have hlog : Tight atTop (fun n => lgammaPositive (point x) (n+1) (p n)) (lgamma x) := by
    simpa only [lgamma_positive_point] using hl
  have he := exp_interval_tight atTop _ p _ hlog hp
  rw [lgamma,Real.exp_log (Real.Gamma_pos_of_pos (by exact_mod_cast hx))] at he
  exact ⟨p,hp,he,hd,fun k hk => poly_positive_point_tight k x hk hx⟩


theorem shifted_point (x : ℚ) (m : ℕ) : shifted (point x) m = point (x+m) := rfl

theorem pow_box_point (x : ℚ) (p : ℕ) : powBox (point x) p = point (x^p) := by
  induction p with
  | zero => simp [powBox]
  | succ p ih => rw [powBox,ih,product_points,pow_succ]

theorem sum_boxes_point (f : ℕ → ℚ) (m : ℕ) :
    sumBoxes (fun i => point (f i)) m = point (∑ i ∈ Finset.range m,f i) := by
  induction m with
  | zero => simp [sumBoxes]
  | succ m ih => rw [sumBoxes,ih,plus_points,Finset.sum_range_succ]

theorem prod_boxes_point (f : ℕ → ℚ) (m : ℕ) :
    prodBoxes (fun i => point (f i)) m = point (∏ i ∈ Finset.range m,f i) := by
  induction m with
  | zero => simp [prodBoxes]
  | succ m ih => rw [prodBoxes,ih,product_points,Finset.prod_range_succ]

theorem reciprocal_factors_point (x : ℚ) (m p : ℕ) :
    reciprocalFactors (point x) m p = point (∑ i ∈ Finset.range m,(1/(x+i))^p) := by
  unfold reciprocalFactors
  simp only [shifted_point]
  change sumBoxes (fun i => powBox (point (1/(x+i))) p) m = _
  simp only [pow_box_point,sum_boxes_point]

theorem shift_product_point (x : ℚ) (m : ℕ) : shiftProduct (point x) m = point (rising x m) := by
  change prodBoxes (fun i => shifted (point x) i) m = _
  simp only [shifted_point,prod_boxes_point,rising]

theorem automatic_shift (x : ℚ) (h : ∀ i : ℕ, x+i ≠ 0) :
    shiftGuard (point x) (⌈-x⌉₊+1) = true := by
  apply decide_eq_true
  change 0 < x+(↑(⌈-x⌉₊+1):ℚ) ∧ ∀ i ∈ Finset.range (⌈-x⌉₊+1), 0 < x+i ∨ x+i < 0
  have hc := Nat.le_ceil (-x)
  push_cast
  exact ⟨by linarith, fun i _ => (lt_or_gt_of_ne (h i)).symm⟩

-- The actual signed point formulas, with exact recurrence corrections.
theorem point_guards (x : ℚ) (m : ℕ) (hg : shiftGuard (point x) m = true) :
    0 < x+m ∧ rising x m ≠ 0 := by
  have h := of_decide_eq_true hg
  refine ⟨h.1,?_⟩
  unfold rising
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  rcases h.2 i hi with hp | hn
  · exact ne_of_gt hp
  · exact ne_of_lt hn

theorem signed_point_inv (x : ℚ) (h : x ≠ 0) : signedInv (point x) = some (point (1/x)) := by
  have hg : excludesZero (point x) = true := decide_eq_true (lt_or_gt_of_ne h).symm
  unfold signedInv
  rw [hg]
  simp [positiveInv,point,one_div]

theorem abs_point (x : ℚ) (h : x ≠ 0) : absNonzero (point x) = some (point |x|) := by
  rcases lt_or_gt_of_ne h with hn | hp
  · simp [absNonzero,point,not_lt_of_ge hn.le,hn,abs_of_neg hn,neg]
  · simp [absNonzero,point,hp,abs_of_pos hp]

theorem log_interval_point (x : ℚ) (n : ℕ) (hx : 0 < x) : logInterval (point x) n = some (logPoint x n) := by
  simp [logInterval,point,hx]

theorem shifted_psi_tight (x : ℚ) (m : ℕ) (p : ℕ → ℕ)
    (h : Tight atTop (fun n => psiPoint (x+m) (n+1) (p n)) (psi ((x:ℝ)+m))) :
    Tight atTop (fun n => psiShiftInterval (point x) m (n+1) (p n))
      (psi ((x:ℝ)+m) - (∑ i ∈ Finset.range m,(1/(x+i))^1 : ℚ)) := by
  have ht := plus_tight atTop _ _ _ _ h
    (neg_tight atTop _ _ (const_tight atTop (∑ i ∈ Finset.range m,(1/(x+i))^1)))
  unfold psiShiftInterval
  simp only [shifted_point,reciprocal_factors_point,sub_eq_add_neg]
  exact ht

theorem shifted_poly_tight (k : ℕ) (x : ℚ) (m : ℕ) (hk : 1 ≤ k) (hx : 0 < x+m) :
    Tight atTop (fun n => polyShiftInterval k (point x) m (n+1))
      (poly k ((x:ℝ)+m) + (((-1:ℚ)^(k+1)*(k.factorial:ℚ))*(∑ i ∈ Finset.range m,(1/(x+i))^(k+1)) : ℚ)) := by
  have ht := poly_positive_point_tight k (x+m) hk hx
  push_cast at ht
  have hv := plus_tight atTop _ _ _ _ ht
    (const_tight atTop (((-1:ℚ)^(k+1)*(k.factorial:ℚ))*(∑ i ∈ Finset.range m,(1/(x+i))^(k+1))))
  simpa only [polyShiftInterval,shifted_point,reciprocal_factors_point,scale,product_points] using hv

/-- Signed point jets admit arbitrarily tight simultaneous bounds. The
    endpoints of a nonzero-width input interval cannot in general do so. -/
def NarrowJet (tol : ℚ) (j : ScalarJet Interval) : Prop :=
    0 ≤ width j.value ∧ width j.value ≤ tol ∧ 0 ≤ width j.first ∧ width j.first ≤ tol ∧
      0 ≤ width j.second ∧ width j.second ≤ tol

instance (tol : ℚ) (j : ScalarJet Interval) : Decidable (NarrowJet tol j) := by
  unfold NarrowJet
  infer_instance

theorem narrow_jet_eventually (j : ℕ → ScalarJet Interval) (v d c : ℝ) (tol : ℚ) (ht : 0 < tol)
    (hv : Tight atTop (fun n => (j n).value) v) (hd : Tight atTop (fun n => (j n).first) d)
    (hc : Tight atTop (fun n => (j n).second) c) (hs : ∀ n, ∃ t : ScalarJet ℝ, (j n).encloses t) :
    ∀ᶠ n in atTop, NarrowJet tol (j n) := by
  have ht' : 0 < (tol:ℝ) := by exact_mod_cast ht
  filter_upwards [(tight_width atTop _ _ hv).eventually (Iio_mem_nhds ht'),
    (tight_width atTop _ _ hd).eventually (Iio_mem_nhds ht'),
    (tight_width atTop _ _ hc).eventually (Iio_mem_nhds ht')] with n hv' hd' hc'
  obtain ⟨t,he⟩ := hs n
  exact ⟨width_nonneg _ _ he.1,by exact_mod_cast hv'.le,width_nonneg _ _ he.2.1,by exact_mod_cast hd'.le,
    width_nonneg _ _ he.2.2,by exact_mod_cast hc'.le⟩

inductive Family where
  | gamma | lgamma | psi | poly (k : ℕ)
  deriving Repr

def eval (f : Family) (x : ℚ) (m n p : ℕ) : Option (ScalarJet Interval) :=
  match f with
  | .gamma => gammaIntervalJet (point x) m n p
  | .lgamma => lgammaIntervalJet (point x) m n p
  | .psi => psiIntervalJet (point x) m n p
  | .poly k => polyIntervalJet k (point x) m n

noncomputable def denote : Family → ℝ → ℝ
  | .gamma => Real.Gamma
  | .lgamma => lgamma
  | .psi => psi
  | .poly k => polyActual k

theorem eval_sound (f : Family) (x : ℚ) (m n p : ℕ) (j : ScalarJet Interval)
    (h : eval f x m n p = some j) : ∃ t, IsJet (denote f) x t ∧ j.encloses t := by
  cases f with
  | gamma => exact gamma_interval_jet_sound _ _ _ _ _ _ (point_sound x) h
  | lgamma => exact lgamma_interval_jet_sound _ _ _ _ _ _ (point_sound x) h
  | psi => exact psi_interval_jet_sound _ _ _ _ _ _ (point_sound x) h
  | poly k => exact poly_interval_jet_sound _ _ _ _ _ _ (point_sound x) h


def validFamily : Family → Prop
  | .poly k => 1 ≤ k
  | _ => True

theorem eval_achieves_tolerance (f : Family) (x : ℚ) (m : ℕ) (tol : ℚ)
    (hg : shiftGuard (point x) m = true) (hf : validFamily f) (ht : 0 < tol) :
    ∃ n p j, eval f x m (n+1) p = some j ∧ NarrowJet tol j := by
  obtain ⟨hx,hprod⟩ := point_guards x m hg
  obtain ⟨p,hp,hl,hd⟩ := positive_point_tight (x+m) hx
  push_cast at hl hd
  let L : ℕ → Interval := fun n => plus (lgammaPoint (x+m) (n+1) (p n)) (neg (logPoint |rising x m| (p n)))
  let V : ℕ → Interval := fun n => product (expInterval (lgammaPoint (x+m) (n+1) (p n)) (p n)) (point (1/rising x m))
  let D : ℕ → Interval := fun n => psiShiftInterval (point x) m (n+1) (p n)
  let P (k : ℕ) : ℕ → Interval := fun n => polyShiftInterval k (point x) m (n+1)
  have eL (n : ℕ) : lgammaShiftInterval (point x) m (n+1) (p n) = some (L n) := by
    simp [lgammaShiftInterval,shift_product_point,abs_point _ hprod,log_interval_point _ _ (abs_pos.mpr hprod),L,shifted_point,lgamma_positive_point]
  have eV (n : ℕ) : gammaShiftInterval (point x) m (n+1) (p n) = some (V n) := by
    simp [gammaShiftInterval,shift_product_point,signed_point_inv _ hprod,V,shifted_point,lgamma_positive_point]
  have hL : Tight atTop L (lgamma ((x:ℝ)+m) + -Real.log (|rising x m|:ℚ)) :=
    plus_tight atTop _ _ _ _ hl (neg_tight atTop _ _ ⟨(log_point_tight _ (abs_pos.mpr hprod)).low.comp hp,
      (log_point_tight _ (abs_pos.mpr hprod)).high.comp hp⟩)
  have hV := product_tight atTop _ _ _ _ (exp_interval_tight atTop _ p _ hl hp)
    (const_tight atTop (1/rising x m))
  have hD := shifted_psi_tight x m p hd
  have hP (k : ℕ) (hk : 1 ≤ k) := shifted_poly_tight k x m hk hx
  have finish (j : ℕ → ScalarJet Interval) (v d c : ℝ)
      (he : ∀ n, eval f x m (n+1) (p n) = some (j n))
      (hv : Tight atTop (fun n => (j n).value) v)
      (hd : Tight atTop (fun n => (j n).first) d)
      (hc : Tight atTop (fun n => (j n).second) c) :
      ∃ n p j, eval f x m (n+1) p = some j ∧ NarrowJet tol j := by
    have hs (n : ℕ) : ∃ t, (j n).encloses t := by
      obtain ⟨t,_,h⟩ := eval_sound f x m (n+1) (p n) _ (he n)
      exact ⟨t,h⟩
    obtain ⟨n,hn⟩ := (narrow_jet_eventually j v d c tol ht hv hd hc hs).exists
    exact ⟨n,p n,j n,he n,hn⟩
  cases f with
  | lgamma =>
    apply finish (fun n => ⟨L n,D n,P 1 n⟩) _ _ _ _ hL hD (hP 1 (by decide))
    intro n
    simp [eval,lgammaIntervalJet,hg,eL,D,P]
  | gamma =>
    apply finish (fun n => ⟨V n,product (V n) (D n),product (V n) (plus (square (D n)) (P 1 n))⟩) _ _ _ _ hV
      (product_tight atTop _ _ _ _ hV hD)
      (product_tight atTop _ _ _ _ hV (plus_tight atTop _ _ _ _ (square_tight atTop _ _ hD) (hP 1 (by decide))))
    intro n
    simp [eval,gammaIntervalJet,hg,eV,D,P]
  | psi =>
    apply finish (fun n => ⟨D n,P 1 n,P 2 n⟩) _ _ _ _ hD (hP 1 (by decide)) (hP 2 (by decide))
    intro n
    simp [eval,psiIntervalJet,hg,D,P]
  | poly k =>
    have hk : 1 ≤ k := hf
    apply finish (fun n => ⟨P k n,P (k+1) n,P (k+2) n⟩) _ _ _ _ (hP k hk) (hP (k+1) (by omega)) (hP (k+2) (by omega))
    intro n
    simp [eval,polyIntervalJet,hg,hk,P]

/-- Finite, deterministic enumeration of both budgets, with no silent
    tolerance relaxation. The shift is automatic; poles fail the guard. -/
def tryBudget (f : Family) (x tol : ℚ) (i : ℕ) : Option (ScalarJet Interval) := do
  let (n,p) := Nat.unpair i
  let j ← eval f x (⌈-x⌉₊+1) (n+1) p
  if NarrowJet tol j then some j else none

def search (f : Family) (x tol : ℚ) (budget : ℕ) : Option (ScalarJet Interval) :=
  (List.range (budget+1)).findSome? (tryBudget f x tol)

theorem search_sound (f : Family) (x tol : ℚ) (budget : ℕ) (j : ScalarJet Interval)
    (h : search f x tol budget = some j) : NarrowJet tol j ∧ ∃ t, IsJet (denote f) x t ∧ j.encloses t := by
  obtain ⟨i,_,hi⟩ := List.exists_of_findSome?_eq_some h
  unfold tryBudget at hi
  obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp hi
  split at he
  next hn =>
    cases he
    exact ⟨hn,eval_sound _ _ _ _ _ _ hv⟩
  next _ => contradiction

theorem search_eventually_accepts (f : Family) (x tol : ℚ) (hx : ∀ i : ℕ, x+i ≠ 0)
    (hf : validFamily f) (ht : 0 < tol) :
    ∃ N, ∀ budget ≥ N, ∃ j, search f x tol budget = some j := by
  obtain ⟨n,p,j,he,hn⟩ := eval_achieves_tolerance f x _ tol (automatic_shift x hx) hf ht
  refine ⟨Nat.pair n p,?_⟩
  intro budget hb
  cases hs : search f x tol budget with
  | some v => exact ⟨v,rfl⟩
  | none =>
    have hnone := List.findSome?_eq_none_iff.mp hs
    have hi := hnone (Nat.pair n p) (List.mem_range.mpr (by omega))
    simp [tryBudget,Nat.unpair_pair,he,hn] at hi

end AxiomADResearch.GammaPointConvergence
