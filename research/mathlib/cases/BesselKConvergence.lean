module
public import AdaptiveInverse
public import BesselKNumericalJets

@[expose] public section

namespace AxiomADResearch.BesselKConvergence
open Filter Set RationalQuadrature IntervalConvergence AdaptiveGrid OwenTConvergence BesselKReference BesselKNumericalJets
open scoped Topology
set_option maxHeartbeats 800000

theorem power_tight (b : ℕ → Interval) (x : ℝ) (hb : Tight atTop b x) (m : ℕ) :
    Tight atTop (fun n => power (b n) m) (x^m) := by
  induction m with
  | zero => simpa only [power,pow_zero,Rat.cast_one] using const_tight (atTop : Filter ℕ) 1
  | succ m ih => simpa only [power,pow_succ] using product_tight atTop _ _ _ _ ih hb

theorem cosh_interval_tight (ns : ℕ → ℕ) (b : ℕ → Interval) (x : ℝ) (hn : Tendsto ns atTop atTop)
    (hb : Tight atTop b x) : Tight atTop (fun j => coshInterval (b j) (ns j)) (Real.cosh x) := by
  have ht := scale_tight atTop (1/2) _ _ (plus_tight atTop _ _ _ _ (exp_interval_tight atTop b ns x hb hn)
    (exp_interval_tight atTop _ ns _ (neg_tight atTop b x hb) hn))
  unfold coshInterval
  convert ht using 2
  rw [Real.cosh_eq]
  push_cast
  ring

theorem exp_clipped_tight (ns : ℕ → ℕ) (b : ℕ → Interval) (x : ℝ) (hn : Tendsto ns atTop atTop)
    (hb : Tight atTop b x) : Tight atTop (fun j => expClipped (b j) (ns j) (ns j)) (Real.exp x) := by
  obtain ⟨C,hC⟩ := exists_nat_gt (|x|+1)
  have he : ∀ᶠ j in atTop, expInterval (b j) (ns j) = expClipped (b j) (ns j) (ns j) := by
    filter_upwards [hb.low.eventually (Ioi_mem_nhds (show x-1<x by linarith)),hn.eventually (eventually_ge_atTop C)] with j hj hN
    have hj' : ¬ (b j).lo < -(ns j:ℚ) := by
      have hN' : (C:ℝ) ≤ ns j := by exact_mod_cast hN
      have hh : -(ns j:ℝ) ≤ ((b j).lo:ℝ) := by linarith [neg_abs_le x]
      exact not_lt_of_ge (by exact_mod_cast hh)
    simp [expClipped,hj']
  have ht := exp_interval_tight atTop b ns x hb hn
  exact ⟨ht.low.congr' (he.mono (fun _ h => congrArg (fun c : Interval => (c.lo:ℝ)) h)),
    ht.high.congr' (he.mono (fun _ h => congrArg (fun c : Interval => (c.hi:ℝ)) h))⟩

theorem kernel_interval_tight (ns : ℕ → ℕ) (nu x t : ℕ → Interval) (v y z : ℝ) (m : ℕ)
    (hn : Tendsto ns atTop atTop) (hv : Tight atTop nu v) (hy : Tight atTop x y) (hz : Tight atTop t z) :
    Tight atTop (fun j => kernelInterval (nu j) (x j) (t j) m (ns j) (ns j)) (kernel v y m z) := by
  have hc := cosh_interval_tight ns t z hn hz
  have he := exp_clipped_tight ns _ _ hn (neg_tight atTop _ _ (product_tight atTop _ _ _ _ hy hc))
  rw [← neg_mul] at he
  have hv := cosh_interval_tight ns _ _ hn (product_tight atTop _ _ _ _ hv hz)
  exact product_tight atTop _ _ _ _ (product_tight atTop _ _ _ _ he hv) (power_tight _ _ hc m)

/-- The finite part of the actual round-29 improper-integral checker. -/
def finiteBox (nu x T : ℚ) (m n : ℕ) : Interval :=
  OwenTNumericalJets.integrate n (point T) (fun t => kernelInterval (point nu) (point x) t m n n)

theorem finite_box_tight (nu x T : ℚ) (m : ℕ) :
    Tight atTop (finiteBox nu x T m) (∫ t in 0..(T:ℝ), kernel nu x m t) := by
  change Tight atTop (fun n => finiteBox nu x T m n) _
  exact integrate_tight T _ _ (fun ns t z hn hz => kernel_interval_tight ns _ _ t nu x z m hn
    (const_tight atTop nu) (const_tight atTop x) hz)
    (fun n t z hz => kernel_interval_sound _ _ _ _ _ _ (point_sound nu) (point_sound x) hz m n n)
    (kernel_continuous nu x m)

def momentBox (nu x T : ℚ) (m n : ℕ) : Interval :=
  let b := finiteBox nu x T m n
  ⟨b.lo,b.hi+(expPoint (-T) n).hi⟩

theorem moment_width_limit (nu x T : ℚ) (m : ℕ) :
    Tendsto (fun n => (width (momentBox nu x T m n):ℝ)) atTop (𝓝 (Real.exp (-T))) := by
  have ht := tight_width atTop _ _ (finite_box_tight nu x T m)
  have he := (exp_point_tight atTop (fun _ : ℕ => -T) id (-(T:ℝ)) (by simpa only [Rat.cast_neg] using (tendsto_const_nhds (x := -(T:ℝ)) : Tendsto (fun _ : ℕ => -(T:ℝ)) atTop (𝓝 (-(T:ℝ))))) tendsto_id).high
  have hh := ht.add he
  rw [zero_add] at hh
  convert hh using 1
  · funext n
    unfold momentBox width
    simp only [id_eq]
    push_cast
    ring

theorem certify_moment_eq (nu x T : ℚ) (m n : ℕ) (hx : 0 < x) (hT : 0 ≤ T) (hg : |nu|+m+1 ≤ x*T/4) :
    certifyMoment nu x T 1 m n n n = some (momentBox nu x T m n) := by
  simp [certifyMoment,momentBox,finiteBox,hx,hT,hg]

def jetBox (nu x T : ℚ) (n : ℕ) : Interval × Interval × Interval :=
  (momentBox nu x T 0 n,neg (momentBox nu x T 1 n),momentBox nu x T 2 n)

theorem certify_jet_eq (nu x T : ℚ) (n : ℕ) (hx : 0 < x) (hT : 0 ≤ T) (hg : |nu|+3 ≤ x*T/4) :
    certifyJet nu x T 1 n n n = some (jetBox nu x T n) := by
  have h0 : |nu|+(0:ℕ)+1 ≤ x*T/4 := by push_cast; linarith
  have h1 : |nu|+(1:ℕ)+1 ≤ x*T/4 := by push_cast; linarith
  have h2 : |nu|+(2:ℕ)+1 ≤ x*T/4 := by push_cast; linarith
  simp [certifyJet,jetBox,certify_moment_eq nu x T 0 n hx hT h0,
    certify_moment_eq nu x T 1 n hx hT h1,certify_moment_eq nu x T 2 n hx hT h2]

theorem neg_width (b : Interval) : width (neg b) = width b := by unfold width neg; dsimp; ring

def GoodJet (tol : ℚ) (j : Interval × Interval × Interval) : Bool :=
  AdaptiveInverse.narrow tol j.1 && AdaptiveInverse.narrow tol j.2.1 && AdaptiveInverse.narrow tol j.2.2

theorem finite_cutoff_exists (nu x tol : ℚ) (hx : 0 < x) (ht : 0 < tol) :
    ∃ T : ℕ, |nu|+3 ≤ x*T/4 ∧ Real.exp (-(T:ℝ)) < (tol:ℝ) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have ht' : (0:ℝ) < tol := by exact_mod_cast ht
  obtain ⟨T,hT⟩ := exists_nat_gt (max (4*(|(nu:ℝ)|+3)/(x:ℝ)) (1/(tol:ℝ)))
  have h1 := (le_max_left _ _).trans_lt hT
  have h2 := (le_max_right _ _).trans_lt hT
  have h1' : |(nu:ℝ)|+3 ≤ (x:ℝ)*T/4 := by
    have he := (div_lt_iff₀ hx').mp h1
    linarith
  refine ⟨T,by exact_mod_cast h1',?_⟩
  rw [Real.exp_neg]
  have hh := (div_lt_iff₀ ht').mp h2
  have he := Real.add_one_le_exp (T:ℝ)
  have hmul := mul_le_mul_of_nonneg_right he ht'.le
  have ht2 : 1 < Real.exp (T:ℝ)*(tol:ℝ) := by nlinarith
  exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using ht2)

theorem good_jet_eventually (nu x T tol : ℚ) (hx : 0 < x) (hT : 0 ≤ T) (hg : |nu|+3 ≤ x*T/4)
    (ht : Real.exp (-(T:ℝ)) < (tol:ℝ)) : ∀ᶠ n in atTop, GoodJet tol (jetBox nu x T n) = true := by
  have h0 := (moment_width_limit nu x T 0).eventually (Iio_mem_nhds ht)
  have h1 := (moment_width_limit nu x T 1).eventually (Iio_mem_nhds ht)
  have h2 := (moment_width_limit nu x T 2).eventually (Iio_mem_nhds ht)
  filter_upwards [h0,h1,h2] with n h0 h1 h2
  have hs := certify_jet_sound nu x T 1 n n n _ _ _ (certify_jet_eq nu x T n hx hT hg)
  have h0' : width (momentBox nu x T 0 n) ≤ tol := by exact_mod_cast (show (width (momentBox nu x T 0 n):ℝ) < tol from h0).le
  have h1' : width (momentBox nu x T 1 n) ≤ tol := by exact_mod_cast (show (width (momentBox nu x T 1 n):ℝ) < tol from h1).le
  have h2' : width (momentBox nu x T 2 n) ≤ tol := by exact_mod_cast (show (width (momentBox nu x T 2 n):ℝ) < tol from h2).le
  have he0 := width_nonneg _ _ hs.2.1
  have he1 := width_nonneg _ _ hs.2.2.1
  have he2 := width_nonneg _ _ hs.2.2.2
  unfold GoodJet jetBox AdaptiveInverse.narrow
  simp only [neg_width,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨he0,h0'⟩,⟨by simpa only [neg_width] using he1,h1'⟩⟩,⟨he2,h2'⟩⟩

/-- Fairly enumerate cutoff and cell/precision budgets independently. -/
def candidate (nu x : ℚ) (code : ℕ) : Option (Interval × Interval × Interval) :=
  let T := (Nat.unpair code).1
  let n := (Nat.unpair code).2
  certifyJet nu x T 1 n n n

def auto (nu x tol : ℚ) (fuel : ℕ) : Option (ℕ × (Interval × Interval × Interval)) :=
  AdaptiveInverse.seek (candidate nu x) (GoodJet tol) fuel

theorem auto_sound (nu x tol : ℚ) (fuel code : ℕ) (j : Interval × Interval × Interval)
    (h : auto nu x tol fuel = some (code,j)) :
    0 < (x:ℝ) ∧ Encloses j.1 (value nu x) ∧ Encloses j.2.1 (deriv (value nu) x) ∧ Encloses j.2.2 (deriv (deriv (value nu)) x) ∧ GoodJet tol j = true := by
  obtain ⟨_,hc,hg⟩ := AdaptiveInverse.seek_sound _ _ _ _ _ h
  have hs := certify_jet_sound nu x (Nat.unpair code).1 1 (Nat.unpair code).2 (Nat.unpair code).2 (Nat.unpair code).2 _ _ _ hc
  exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,hg⟩

theorem auto_eventual (nu x tol : ℚ) (hx : 0 < x) (ht : 0 < tol) : ∃ fuel code j, auto nu x tol fuel = some (code,j) := by
  obtain ⟨T,hg,hT⟩ := finite_cutoff_exists nu x tol hx ht
  obtain ⟨n,hn⟩ := (good_jet_eventually nu x T tol hx (by positivity) hg hT).exists
  have hc : candidate nu x (Nat.pair T n) = some (jetBox nu x T n) := by
    simpa [candidate,Nat.unpair_pair] using certify_jet_eq nu x T n hx (by positivity) hg
  obtain ⟨p,hp⟩ := AdaptiveInverse.seek_complete (candidate nu x) (GoodJet tol) (Nat.pair T n) (Nat.pair T n) _ le_rfl hc hn
  exact ⟨Nat.pair T n,p.1,p.2,hp⟩

end AxiomADResearch.BesselKConvergence
