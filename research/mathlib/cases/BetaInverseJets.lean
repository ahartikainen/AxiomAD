module
public import BetaAdaptiveReference

@[expose] public section

namespace AxiomADResearch.BetaInverseJets
open RationalQuadrature IntervalConvergence RationalRootPowers BetaAdaptiveReference BetaInverseReference
open Filter Set
open scoped Topology
set_option maxHeartbeats 1500000

abbrev Jet := Interval × Interval × Interval

def complement (z : Interval) : Interval := plus (point 1) (neg z)

theorem complement_sound (z : Interval) (x : ℝ) (hz : Encloses z x) :
    Encloses (complement z) (1-x) := by
  simpa only [complement,Rat.cast_one,sub_eq_add_neg] using
    plus_sound _ _ _ _ (point_sound 1) (neg_sound _ _ hz)

theorem complement_tight (z : ℕ → Interval) (x : ℝ) (hz : Tight atTop z x) :
    Tight atTop (fun n => complement (z n)) (1-x) := by
  simpa only [complement,Rat.cast_one,sub_eq_add_neg] using
    plus_tight atTop _ _ _ _ (const_tight atTop 1) (neg_tight atTop _ _ hz)

/-- The arithmetic candidate has no implicit acceptance. In particular,
    reciprocals must not be used until their positive lower bounds are checked. -/
def pdfBox (a b : ℚ) (z : Interval) (n : ℕ) : Interval :=
  product (product (signedPositive (a-1) z n) (signedPositive (b-1) (complement z) n))
    (positiveInv (normBox a b n))

def scoreBox (a b : ℚ) (z : Interval) : Interval :=
  plus (scale (a-1) (positiveInv z)) (neg (scale (b-1) (positiveInv (complement z))))

theorem pdf_box_sound (a b : ℚ) (z : Interval) (x : ℝ) (n : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hz : Encloses z x)
    (hl : 0 < z.lo) (hu : 0 < (complement z).lo) (hn : 0 < (normBox a b n).lo) :
    Encloses (pdfBox a b z n) (pdf a b x) := by
  have h := product_sound _ _ _ _ (product_sound _ _ _ _
    (signed_positive_sound (a-1) z n x hl hz)
    (signed_positive_sound (b-1) _ n _ hu (complement_sound z x hz)))
    (positive_inv_sound _ _ (norm_box_sound a b n ha hb) hn)
  simpa [pdfBox,pdf,betaDensity,div_eq_mul_inv] using h

theorem score_box_sound (a b : ℚ) (z : Interval) (x : ℝ) (hz : Encloses z x)
    (hl : 0 < z.lo) (hu : 0 < (complement z).lo) : Encloses (scoreBox a b z) (score a b x) := by
  have h := plus_sound _ _ _ _ (scale_sound (a-1) _ _ (positive_inv_sound _ _ hz hl))
    (neg_sound _ _ (scale_sound (b-1) _ _ (positive_inv_sound _ _ (complement_sound z x hz) hu)))
  simpa [scoreBox,score,div_eq_mul_inv,sub_eq_add_neg] using h

theorem pdf_box_tight (a b : ℚ) (z : ℕ → Interval) (x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (h1 : x < 1) (hz : Tight atTop z x) :
    Tight atTop (fun n => pdfBox a b (z n) n) (pdf a b x) := by
  have h := product_tight atTop _ _ _ _ (product_tight atTop _ _ _ _
    (signed_positive_tight atTop (a-1) z id x hx hz tendsto_id)
    (signed_positive_tight atTop (b-1) _ id (1-x) (by linarith) (complement_tight z x hz) tendsto_id))
    (positive_inv_tight atTop _ _ (norm_box_tight a b ha hb)
      (beta_norm_pos (a:ℝ) b (by exact_mod_cast ha) (by exact_mod_cast hb)))
  simpa [pdfBox,pdf,betaDensity,div_eq_mul_inv,id] using h

theorem score_box_tight (a b : ℚ) (z : ℕ → Interval) (x : ℝ) (hx : 0 < x) (h1 : x < 1)
    (hz : Tight atTop z x) : Tight atTop (fun n => scoreBox a b (z n)) (score a b x) := by
  have h := plus_tight atTop _ _ _ _ (scale_tight atTop (a-1) _ _ (positive_inv_tight atTop _ _ hz hx))
    (neg_tight atTop _ _ (scale_tight atTop (b-1) _ _
      (positive_inv_tight atTop _ _ (complement_tight z x hz) (by linarith))))
  simpa [scoreBox,score,div_eq_mul_inv,sub_eq_add_neg] using h

def jetBox (a b : ℚ) (z : Interval) (n : ℕ) : Jet :=
  let d := positiveInv (pdfBox a b z n)
  (z,d,neg (product (scoreBox a b z) (square d)))

def guarded (a b : ℚ) (z : Interval) (n : ℕ) : Prop :=
  0 < z.lo ∧ 0 < (complement z).lo ∧ 0 < (normBox a b n).lo ∧ 0 < (pdfBox a b z n).lo

instance (a b : ℚ) (z : Interval) (n : ℕ) : Decidable (guarded a b z n) := by
  unfold guarded
  infer_instance

def JetSound (a b p : ℚ) (j : Jet) : Prop :=
  Encloses j.1 (quantile a b p) ∧ Encloses j.2.1 (deriv (quantile a b) p) ∧
  Encloses j.2.2 (deriv (deriv (quantile a b)) p)

theorem jet_box_sound (a b p : ℚ) (z : Interval) (n : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (h1 : p < 1)
    (hz : Encloses z (quantile a b p)) (hg : guarded a b z n) : JetSound a b p (jetBox a b z n) := by
  have hd := positive_inv_sound _ _ (pdf_box_sound a b z _ n ha hb hz hg.1 hg.2.1 hg.2.2.1) hg.2.2.2
  have hs := neg_sound _ _ (product_sound _ _ _ _ (score_box_sound a b z _ hz hg.1 hg.2.1) (square_sound _ _ hd))
  unfold JetSound
  rw [(quantile_derivative (a:ℝ) b p (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hp) (by exact_mod_cast h1)).deriv,
    (quantile_second (a:ℝ) b p (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hp) (by exact_mod_cast h1)).deriv]
  refine ⟨hz,hd,?_⟩
  simpa [jetBox,div_eq_mul_inv,inv_pow] using hs

def good (tol : ℚ) (j : Jet) : Bool :=
  AdaptiveInverse.narrow tol j.1 && AdaptiveInverse.narrow tol j.2.1 && AdaptiveInverse.narrow tol j.2.2

theorem good_widths (tol : ℚ) (j : Jet) (h : good tol j = true) :
    width j.1 ≤ tol ∧ width j.2.1 ≤ tol ∧ width j.2.2 ≤ tol := by
  simp only [good,Bool.and_eq_true,AdaptiveInverse.narrow,decide_eq_true_eq] at h
  exact ⟨h.1.1.2,h.1.2.2,h.2.2⟩

theorem eventual_guard (a b : ℚ) (z : ℕ → Interval) (x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (h1 : x < 1) (hz : Tight atTop z x) : ∀ᶠ n in atTop, guarded a b (z n) n := by
  filter_upwards [eventual_positive atTop _ _ hz hx,
    eventual_positive atTop _ _ (complement_tight z x hz) (show 0 < 1-x by linarith),
    eventual_positive atTop _ _ (norm_box_tight a b ha hb) (beta_norm_pos (a:ℝ) b (by exact_mod_cast ha) (by exact_mod_cast hb)),
    eventual_positive atTop _ _ (pdf_box_tight a b z x ha hb hx h1 hz)
      (pdf_positive (a:ℝ) b x (by exact_mod_cast ha) (by exact_mod_cast hb) hx h1)] with n h0 h1' h2 h3
  exact ⟨h0,h1',h2,h3⟩

theorem eventual_narrow (z : ℕ → Interval) (x : ℝ) (hz : Tight atTop z x)
    (hs : ∀ᶠ n in atTop, Encloses (z n) x) (tol : ℚ) (ht : 0 < tol) :
    ∀ᶠ n in atTop, AdaptiveInverse.narrow tol (z n) = true := by
  have ht' : (0:ℝ) < tol := by exact_mod_cast ht
  filter_upwards [(tight_width atTop z x hz).eventually (Iio_mem_nhds ht'),hs] with n hn he
  have hw : width (z n) ≤ tol := by exact_mod_cast (show (width (z n):ℝ) < tol from hn).le
  exact decide_eq_true ⟨width_nonneg _ _ he,hw⟩

theorem eventual_jet (a b p : ℚ) (z : ℕ → Interval) (tol : ℚ) (ht : 0 < tol)
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (h1 : p < 1)
    (hz : Tight atTop z (quantile a b p)) (hs : ∀ n, Encloses (z n) (quantile a b p)) :
    ∀ᶠ n in atTop, guarded a b (z n) n ∧ good tol (jetBox a b (z n) n) = true := by
  let x := quantile a b p
  have hx := (quantile_spec (a:ℝ) b p (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hp) (by exact_mod_cast h1)).1
  have hg := eventual_guard a b z x ha hb hx.1 hx.2 hz
  have hd := positive_inv_tight atTop _ _ (pdf_box_tight a b z x ha hb hx.1 hx.2 hz)
    (pdf_positive (a:ℝ) b x (by exact_mod_cast ha) (by exact_mod_cast hb) hx.1 hx.2)
  have hc := neg_tight atTop _ _ (product_tight atTop _ _ _ _ (score_box_tight a b z x hx.1 hx.2 hz)
    (square_tight atTop _ _ hd))
  have he : ∀ᶠ n in atTop, JetSound a b p (jetBox a b (z n) n) := hg.mono fun n hn =>
    jet_box_sound a b p (z n) n ha hb hp h1 (hs n) hn
  have hd' : Tight atTop (fun n => (jetBox a b (z n) n).2.1) (deriv (quantile a b) p) := by
    rw [(quantile_derivative (a:ℝ) b p (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hp) (by exact_mod_cast h1)).deriv]
    exact hd
  have hc' : Tight atTop (fun n => (jetBox a b (z n) n).2.2) (deriv (deriv (quantile a b)) p) := by
    rw [(quantile_second (a:ℝ) b p (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hp) (by exact_mod_cast h1)).deriv]
    simpa [x,jetBox,div_eq_mul_inv,inv_pow] using hc
  filter_upwards [hg,eventual_narrow z x hz (Eventually.of_forall hs) tol ht,
    eventual_narrow _ _ hd' (he.mono fun n h => h.2.1) tol ht,
    eventual_narrow _ _ hc' (he.mono fun n h => h.2.2) tol ht] with n hg' h0 h1' h2
  exact ⟨hg',by simp only [good,Bool.and_eq_true]; exact ⟨⟨h0,h1'⟩,h2⟩⟩

def candidate (a b p : ℚ) (code : ℕ) : Option Jet := do
  let (budget,n) := Nat.unpair code
  let z ← AdaptiveInverse.triRefine (compare a b p) budget n ⟨0,1⟩
  if guarded a b z n then pure (jetBox a b z n) else none

def auto (a b p tol : ℚ) (fuel : ℕ) : Option (ℕ × Jet) :=
  if 0 < a ∧ 0 < b ∧ 0 < p ∧ p < 1 ∧ 0 < tol then
    AdaptiveInverse.seek (candidate a b p) (good tol) fuel else none

theorem candidate_sound (a b p : ℚ) (code : ℕ) (j : Jet) (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (h1 : p < 1) (h : candidate a b p code = some j) : JetSound a b p j := by
  have hx := (quantile_spec (a:ℝ) b p (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hp) (by exact_mod_cast h1)).1
  unfold candidate at h
  dsimp only at h
  obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next hg =>
    cases h
    exact jet_box_sound a b p z _ ha hb hp h1
      (AdaptiveInverse.tri_refine_sound _ _ (compare_sound a b p ha hb hp h1) _ _ ⟨0,1⟩ z
        ⟨by simpa using hx.1.le,by simpa using hx.2.le⟩ hz).1 hg
  next _ => contradiction

theorem auto_sound (a b p tol : ℚ) (fuel code : ℕ) (j : Jet) (h : auto a b p tol fuel = some (code,j)) :
    JetSound a b p j ∧ good tol j = true := by
  unfold auto at h
  split at h
  next hg =>
    obtain ⟨_,hc,hw⟩ := AdaptiveInverse.seek_sound _ _ _ _ _ h
    exact ⟨candidate_sound a b p code j hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hc,hw⟩
  next _ => contradiction

theorem auto_eventual (a b p tol : ℚ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (h1 : p < 1) (ht : 0 < tol) :
    ∃ fuel code j, auto a b p tol fuel = some (code,j) := by
  let x := quantile a b p
  have hx := (quantile_spec (a:ℝ) b p (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hp) (by exact_mod_cast h1)).1
  have hstart : Encloses ⟨0,1⟩ x := ⟨by simpa using hx.1.le,by simpa using hx.2.le⟩
  have hc := compare_sound a b p ha hb hp h1
  have hd := compare_decides a b p ha hb hp h1
  choose budget z hz using fun n => AdaptiveInverse.tri_refine_eventual _ _ hc hd n ⟨0,1⟩ hstart
  have hspec := fun n => AdaptiveInverse.tri_refine_sound _ _ hc (budget n) n ⟨0,1⟩ (z n) hstart (hz n)
  have hs : ∀ n, Encloses (z n) x := fun n => (hspec n).1
  have hzt : Tight atTop z x := by
    apply tight_of_width atTop z (fun _ => x) _ tendsto_const_nhds (Eventually.of_forall hs)
    apply squeeze_zero' _ _ (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 2/3 by norm_num) (show (2/3:ℝ) < 1 by norm_num))
    · exact Eventually.of_forall fun n => by exact_mod_cast width_nonneg _ _ (hs n)
    · apply Eventually.of_forall
      intro n
      have hw : width (z n) ≤ (2/3:ℚ)^n := by simpa [IntervalConvergence.width] using (hspec n).2
      simpa only [Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] using (show (width (z n):ℝ) ≤ ((2/3:ℚ)^n:ℚ) from by exact_mod_cast hw)
  obtain ⟨n,hg,hw⟩ := (eventual_jet a b p z tol ht ha hb hp h1 hzt hs).exists
  have hcan : candidate a b p (Nat.pair (budget n) n) = some (jetBox a b (z n) n) := by
    simp [candidate,Nat.unpair_pair,hz n,hg]
  obtain ⟨r,hr⟩ := AdaptiveInverse.seek_complete (candidate a b p) (good tol) (Nat.pair (budget n) n)
    (Nat.pair (budget n) n) _ le_rfl hcan hw
  exact ⟨Nat.pair (budget n) n,r.1,r.2,by simp [auto,ha,hb,hp,h1,ht,hr]⟩

end AxiomADResearch.BetaInverseJets
