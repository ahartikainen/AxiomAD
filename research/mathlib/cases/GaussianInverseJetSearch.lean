module
public import GaussianInverseJets

@[expose] public section

namespace AxiomADResearch.GaussianInverseJetSearch
open Filter Set RationalQuadrature IntervalConvergence GaussianAdaptive AdaptiveInverse GaussianInverseJets
open scoped Topology
set_option maxHeartbeats 800000

/-- The two supported inverses share a single certified search. -/
inductive Kind where
  | normal
  | complementaryError
  deriving DecidableEq, Repr

def valid : Kind → ℚ → Prop
  | .normal,p => 0 < p ∧ p < 1
  | .complementaryError,p => 0 < p ∧ p < 2

def ValidReal : Kind → ℝ → Prop
  | .normal,p => 0 < p ∧ p < 1
  | .complementaryError,p => 0 < p ∧ p < 2

instance (k : Kind) (p : ℚ) : Decidable (valid k p) := by cases k <;> unfold valid <;> infer_instance

theorem valid_cast (k : Kind) (p : ℚ) (hp : valid k p) : ValidReal k p := by
  cases k <;> unfold valid at hp <;> unfold ValidReal <;> exact ⟨by exact_mod_cast hp.1,by exact_mod_cast hp.2⟩

def shape : Kind → ℚ
  | .normal => 1/2
  | .complementaryError => 1

def slopeScale : Kind → ℚ
  | .normal => 1
  | .complementaryError => -1/2

def curvatureScale : Kind → ℚ
  | .normal => 1
  | .complementaryError => 1/4

noncomputable def target : Kind → ℝ → ℝ
  | .normal => quantile (1/2)
  | .complementaryError => erfcInv

theorem target_derivative (k : Kind) (p : ℝ) (hp : ValidReal k p) :
    HasDerivAt (target k) (slopeScale k * slope (shape k) (target k p)) p := by
  cases k
  · simpa [target,slopeScale,shape] using quantile_derivative (1/2) p (by norm_num) hp.1 hp.2
  · have h := erfc_inv_derivative p hp.1 hp.2
    apply h.congr_deriv
    norm_num [target,slopeScale,shape]

theorem target_second (k : Kind) (p : ℝ) (hp : ValidReal k p) :
    HasDerivAt (deriv (target k)) (curvatureScale k * curvature (shape k) (target k p)) p := by
  cases k
  · simpa [target,curvatureScale,shape] using quantile_second (1/2) p (by norm_num) hp.1 hp.2
  · simpa [target,curvatureScale,shape] using erfc_inv_second p hp.1 hp.2

abbrev Jet := Interval × Interval × Interval

def JetSound (j : Jet) (f : ℝ → ℝ) (p : ℝ) : Prop :=
  Encloses j.1 (f p) ∧ Encloses j.2.1 (deriv f p) ∧ Encloses j.2.2 (deriv (deriv f) p)

def makeJet (k : Kind) (z : Interval) (n : ℕ) : Jet :=
  (z,scale (slopeScale k) (slopeBox (shape k) z n),
    scale (curvatureScale k) (curvatureBox (shape k) z n))

theorem shape_positive (k : Kind) : 0 < shape k := by cases k <;> norm_num [shape]

theorem make_jet_sound (k : Kind) (z : Interval) (p : ℝ) (hp : ValidReal k p)
    (hz : Encloses z (target k p)) (n : ℕ) : JetSound (makeJet k z n) (target k) p := by
  unfold JetSound
  rw [(target_derivative k p hp).deriv,(target_second k p hp).deriv]
  exact ⟨hz,scale_sound _ _ _ (slope_box_sound _ _ _ hz (shape_positive k) n),
    scale_sound _ _ _ (curvature_box_sound _ _ _ hz (shape_positive k) n)⟩

def GoodJet (tol : ℚ) (j : Jet) : Bool := narrow tol j.1 && narrow tol j.2.1 && narrow tol j.2.2

theorem good_jet_bounds (tol : ℚ) (j : Jet) (h : GoodJet tol j = true) :
    width j.1 ≤ tol ∧ width j.2.1 ≤ tol ∧ width j.2.2 ≤ tol := by
  simp only [GoodJet,Bool.and_eq_true,narrow,decide_eq_true_eq] at h
  exact ⟨h.1.1.2,h.1.2.2,h.2.2⟩

theorem good_jet_centers (tol : ℚ) (j : Jet) (f : ℝ → ℝ) (p : ℝ) (hs : JetSound j f p)
    (hg : GoodJet tol j = true) :
    |(center j.1:ℝ)-f p| ≤ (tol:ℝ)/2 ∧
    |(center j.2.1:ℝ)-deriv f p| ≤ (tol:ℝ)/2 ∧
    |(center j.2.2:ℝ)-deriv (deriv f) p| ≤ (tol:ℝ)/2 := by
  simp only [GoodJet,Bool.and_eq_true] at hg
  exact ⟨narrow_sound _ _ _ hs.1 hg.1.1,narrow_sound _ _ _ hs.2.1 hg.1.2,
    narrow_sound _ _ _ hs.2.2 hg.2⟩

theorem narrow_eventual (z : ℕ → Interval) (x : ℝ) (hz : Tight atTop z x)
    (hs : ∀ n, Encloses (z n) x) (tol : ℚ) (ht : 0 < tol) :
    ∀ᶠ n in atTop, narrow tol (z n) = true := by
  have ht' : (0:ℝ) < tol := by exact_mod_cast ht
  filter_upwards [(tight_width atTop z x hz).eventually (Iio_mem_nhds ht')] with n hn
  have hw : width (z n) ≤ tol := by exact_mod_cast (show (width (z n):ℝ) < tol from hn).le
  exact decide_eq_true ⟨width_nonneg _ _ (hs n),hw⟩

theorem make_jet_eventual (k : Kind) (z : ℕ → Interval) (p : ℝ) (_hp : ValidReal k p)
    (hz : Tight atTop z (target k p)) (hs : ∀ n, Encloses (z n) (target k p))
    (tol : ℚ) (ht : 0 < tol) : ∀ᶠ n in atTop, GoodJet tol (makeJet k (z n) n) = true := by
  let x := target k p
  have h0 := narrow_eventual z x hz hs tol ht
  have h1 := narrow_eventual (fun n => scale (slopeScale k) (slopeBox (shape k) (z n) n))
    (slopeScale k*slope (shape k) x)
    (scale_tight atTop _ _ _ (slope_box_tight _ _ _ (shape_positive k) hz))
    (fun n => scale_sound _ _ _ (slope_box_sound _ _ _ (hs n) (shape_positive k) n)) tol ht
  have h2 := narrow_eventual (fun n => scale (curvatureScale k) (curvatureBox (shape k) (z n) n))
    (curvatureScale k*curvature (shape k) x)
    (scale_tight atTop _ _ _ (curvature_box_tight _ _ _ (shape_positive k) hz))
    (fun n => scale_sound _ _ _ (curvature_box_sound _ _ _ (hs n) (shape_positive k) n)) tol ht
  filter_upwards [h0,h1,h2] with n hn0 hn1 hn2
  simp [GoodJet,makeJet,hn0,hn1,hn2]

def rootAuto (k : Kind) : ℚ → ℚ → ℕ → Option (ℕ × Interval) :=
  match k with
  | .normal => normalAuto
  | .complementaryError => erfcAuto

theorem root_auto_sound (k : Kind) (p tol : ℚ) (hp : valid k p) (fuel i : ℕ) (z : Interval)
    (h : rootAuto k p tol fuel = some (i,z)) : Encloses z (target k p) := by
  have hr := valid_cast k p hp
  cases k
  · exact (normal_auto_sound p tol fuel i z (target .normal p)
      (quantile_spec _ _ (by norm_num) hr.1 hr.2) h).1
  · exact (erfc_auto_sound p tol fuel i z (target .complementaryError p) (erfc_inv_spec p hr.1 hr.2) h).1

theorem inverse_auto_narrow (cmp : ℚ → ℕ → Option Bool) (grid : ℕ → Interval) (tol : ℚ)
    (fuel i : ℕ) (z : Interval) (h : inverseAuto cmp grid tol fuel = some (i,z)) : narrow tol z = true := by
  obtain ⟨b,_,h⟩ := Option.bind_eq_some_iff.mp h
  exact (seek_sound _ _ _ _ _ h).2.2

theorem root_auto_narrow (k : Kind) (p tol : ℚ) (fuel i : ℕ) (z : Interval)
    (h : rootAuto k p tol fuel = some (i,z)) : narrow tol z = true := by
  cases k
  · change normalAuto p tol fuel = some (i,z) at h
    unfold normalAuto at h
    split at h
    next _ => exact inverse_auto_narrow _ _ _ _ _ _ h
    next _ => contradiction
  · change erfcAuto p tol fuel = some (i,z) at h
    unfold erfcAuto at h
    split at h
    next _ => exact inverse_auto_narrow _ _ _ _ _ _ h
    next _ => contradiction

theorem root_auto_eventual (k : Kind) (p tol : ℚ) (hp : valid k p) (ht : 0 < tol) :
    ∃ fuel i z, rootAuto k p tol fuel = some (i,z) := by
  cases k
  · exact normal_auto_eventual p tol hp.1 hp.2 ht
  · exact erfc_auto_eventual p tol hp.1 hp.2 ht

def rootTol (n : ℕ) : ℚ := 1/2^n

theorem root_tol_pos (n : ℕ) : 0 < rootTol n := by unfold rootTol; positivity

theorem root_tol_limit : Tendsto (fun n => (rootTol n:ℝ)) atTop (𝓝 0) := by
  simpa [rootTol,div_eq_mul_inv,inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) < 1 by norm_num))

theorem root_sequence_tight (k : Kind) (p : ℚ) (hp : valid k p)
    (fuel i : ℕ → ℕ) (z : ℕ → Interval)
    (hz : ∀ n, rootAuto k p (rootTol n) (fuel n) = some (i n,z n)) :
    Tight atTop z (target k p) := by
  have hs : ∀ n, Encloses (z n) (target k p) := fun n => root_auto_sound k p _ hp _ _ _ (hz n)
  apply tight_of_width atTop z (fun _ => target k p) _ tendsto_const_nhds (Eventually.of_forall hs)
  apply squeeze_zero' _ _ root_tol_limit
  · exact Eventually.of_forall fun n => by exact_mod_cast width_nonneg _ _ (hs n)
  · exact Eventually.of_forall fun n => by
      exact_mod_cast (of_decide_eq_true (root_auto_narrow k p _ _ _ _ (hz n))).2

/-- Fairly enumerate root accuracy, arithmetic accuracy and the budget for
inversion; never silently relax the requested accuracy of any jet component. -/
def candidate (k : Kind) (p : ℚ) (code : ℕ) : Option Jet := do
  let (n,fuel) := Nat.unpair code
  let (_,z) ← rootAuto k p (rootTol n) fuel
  pure (makeJet k z n)

def auto (k : Kind) (p tol : ℚ) (fuel : ℕ) : Option (ℕ × Jet) :=
  if valid k p then seek (candidate k p) (GoodJet tol) fuel else none

theorem candidate_sound (k : Kind) (p : ℚ) (hp : valid k p) (code : ℕ) (j : Jet)
    (h : candidate k p code = some j) : JetSound j (target k) p := by
  unfold candidate at h
  cases he : rootAuto k p (rootTol (Nat.unpair code).1) (Nat.unpair code).2 with
  | none => simp [he] at h
  | some r =>
    simp [he] at h
    subst j
    exact make_jet_sound _ _ _ (valid_cast k p hp) (root_auto_sound k p _ hp _ _ _ he) _

theorem auto_sound (k : Kind) (p tol : ℚ) (fuel code : ℕ) (j : Jet)
    (h : auto k p tol fuel = some (code,j)) : valid k p ∧ JetSound j (target k) p ∧ GoodJet tol j = true := by
  unfold auto at h
  split at h
  next hp =>
    obtain ⟨_,hc,hg⟩ := seek_sound _ _ _ _ _ h
    exact ⟨hp,candidate_sound k p hp code j hc,hg⟩
  next _ => contradiction

theorem auto_eventual (k : Kind) (p tol : ℚ) (hp : valid k p) (ht : 0 < tol) :
    ∃ fuel code j, auto k p tol fuel = some (code,j) := by
  have hex : ∀ n, ∃ fuel i z, rootAuto k p (rootTol n) fuel = some (i,z) :=
    fun n => root_auto_eventual k p _ hp (root_tol_pos n)
  choose fuel i z hz using hex
  have hzt := root_sequence_tight k p hp fuel i z hz
  have hs : ∀ n, Encloses (z n) (target k p) := fun n => root_auto_sound k p _ hp _ _ _ (hz n)
  obtain ⟨n,hn⟩ := (make_jet_eventual k z p (valid_cast k p hp) hzt hs tol ht).exists
  have hc : candidate k p (Nat.pair n (fuel n)) = some (makeJet k (z n) n) := by
    simp [candidate,Nat.unpair_pair,hz n]
  obtain ⟨r,hr⟩ := seek_complete (candidate k p) (GoodJet tol) (Nat.pair n (fuel n))
    (Nat.pair n (fuel n)) _ le_rfl hc hn
  exact ⟨Nat.pair n (fuel n),r.1,r.2,by simp [auto,hp,hr]⟩

theorem auto_reject_invalid (k : Kind) (p tol : ℚ) (fuel : ℕ) (hp : ¬ valid k p) :
    auto k p tol fuel = none := by simp [auto,hp]

end AxiomADResearch.GaussianInverseJetSearch
