module
public import BesselNumericalJets
public import HypergeometricArgumentJets

@[expose] public section

namespace AxiomADResearch.SeriesJetConvergence
open Filter Set
open scoped Topology
open SeriesTailCertificates HypergeometricSeriesCertificates

/-- The actual reported tail radius converges, rather than merely the
    unknown approximation error. -/
theorem radius_limit (t r : ℕ → ℝ) (q : ℝ) (hs : Summable t)
    (hr : Tendsto r atTop (𝓝 q)) (hq : q < 1) :
    Tendsto (fun n => |t n|/(1-r n)) atTop (𝓝 0) := by
  have ht := hs.tendsto_atTop_zero.abs
  have hd := (tendsto_const_nhds (x := (1:ℝ))).sub hr
  have hh := ht.div hd (sub_ne_zero.mpr hq.ne')
  have he : ((fun n => |t n|) / fun n => 1-r n) = (fun n => |t n|/(1-r n)) := by
    funext n
    simp only [Pi.div_apply]
  rw [he,abs_zero,zero_div] at hh
  exact hh

theorem eventual_radius (t r : ℕ → ℝ) (q tol : ℝ) (hs : Summable t)
    (hr : Tendsto r atTop (𝓝 q)) (hq : q < 1) (ht : 0 < tol) :
    ∀ᶠ n in atTop, |t n|/(1-r n) < tol :=
  (radius_limit t r q hs hr hq).eventually (Iio_mem_nhds ht)

abbrev Ball := ℚ × ℚ
abbrev Jet := Ball × Ball × Ball

def Good (tol : ℚ) (b : Ball) : Prop := 0 ≤ b.2 ∧ b.2 ≤ tol

def JetGood (tol : ℚ) (b : Jet) : Prop := Good tol b.1 ∧ Good tol b.2.1 ∧ Good tol b.2.2

instance (tol : ℚ) (b : Ball) : Decidable (Good tol b) := inferInstanceAs (Decidable (0 ≤ b.2 ∧ b.2 ≤ tol))
instance (tol : ℚ) (b : Jet) : Decidable (JetGood tol b) := inferInstanceAs (Decidable (Good tol b.1 ∧ Good tol b.2.1 ∧ Good tol b.2.2))

def admit (f : ℕ → Option Jet) (tol : ℚ) (N : ℕ) : Option Jet := do
  let j ← f N
  if JetGood tol j then some j else none

theorem admit_sound (f : ℕ → Option Jet) (tol : ℚ) (N : ℕ) (j : Jet)
    (h : admit f tol N = some j) : f N = some j ∧ JetGood tol j := by
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next hg => cases h; exact ⟨hb,hg⟩
  next _ => contradiction

theorem admit_eventually (f : ℕ → Option Jet) (tol : ℚ)
    (h : ∀ᶠ N in atTop, ∃ j, f N = some j ∧ JetGood tol j) :
    ∀ᶠ N in atTop, ∃ j, admit f tol N = some j := by
  filter_upwards [h] with N hn
  obtain ⟨j,hj,hg⟩ := hn
  exact ⟨j,by simp [admit,hj,hg]⟩

/-- Sequential search with an explicit finite precision budget. -/
def seek (f : ℕ → Option Jet) (tol : ℚ) : ℕ → Option (ℕ × Jet)
  | 0 => (admit f tol 0).map (fun j => (0,j))
  | N+1 => match seek f tol N with
    | some b => some b
    | none => (admit f tol (N+1)).map (fun j => (N+1,j))

theorem seek_sound (f : ℕ → Option Jet) (tol : ℚ) (budget N : ℕ) (j : Jet)
    (h : seek f tol budget = some (N,j)) : N ≤ budget ∧ f N = some j ∧ JetGood tol j := by
  induction budget with
  | zero =>
    cases he : admit f tol 0 <;> simp [seek,he] at h
    next b =>
      obtain ⟨rfl,rfl⟩ := h.symm
      exact ⟨le_rfl,admit_sound _ _ _ _ he⟩
  | succ k ih =>
    simp only [seek] at h
    split at h
    next p hp =>
      rw [Option.some.injEq] at h
      subst p
      have he := ih hp
      exact ⟨he.1.trans (Nat.le_succ k),he.2⟩
    next _ hp =>
      cases he : admit f tol (k+1) <;> simp [he] at h
      next b =>
        obtain ⟨rfl,rfl⟩ := h.symm
        exact ⟨le_rfl,admit_sound _ _ _ _ he⟩

theorem seek_preserves (f : ℕ → Option Jet) (tol : ℚ) (budget m : ℕ) (p : ℕ × Jet)
    (h : seek f tol budget = some p) : seek f tol (budget+m) = some p := by
  induction m with
  | zero => simpa using h
  | succ m ih => rw [Nat.add_succ,seek,ih]

theorem seek_complete (f : ℕ → Option Jet) (tol : ℚ) (N : ℕ) (j : Jet)
    (h : admit f tol N = some j) : ∃ p, seek f tol N = some p := by
  cases N with
  | zero => exact ⟨(0,j),by simp [seek,h]⟩
  | succ k =>
    cases he : seek f tol k with
    | none => exact ⟨(k+1,j),by simp [seek,he,h]⟩
    | some p => exact ⟨p,by simp [seek,he]⟩

theorem seek_eventually (f : ℕ → Option Jet) (tol : ℚ)
    (h : ∀ᶠ N in atTop, ∃ j, f N = some j ∧ JetGood tol j) :
    ∃ budget p, seek f tol budget = some p := by
  obtain ⟨N,j,hj⟩ := (admit_eventually f tol h).exists
  obtain ⟨p,hp⟩ := seek_complete _ _ _ _ hj
  exact ⟨N,p,hp⟩

theorem good_scale (k tol : ℚ) (b : Ball) (_ht : 0 < tol)
    (h : Good (tol/(1+|k|)) b) : Good tol (HypergeometricArgumentJets.scaleBall k b) := by
  unfold Good HypergeometricArgumentJets.scaleBall at *
  have hp : (0:ℚ) < 1+|k| := by positivity
  refine ⟨mul_nonneg (abs_nonneg _) h.1,?_⟩
  have he := (le_div_iff₀ hp).mp h.2
  nlinarith [mul_nonneg h.1 (abs_nonneg k)]

theorem good_add (tol₁ tol₂ : ℚ) (a b : Ball) (ha : Good tol₁ a) (hb : Good tol₂ b) :
    Good (tol₁+tol₂) (BesselNumericalJets.addBall a b) := by
  exact ⟨add_nonneg ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem good_mono (s t : ℚ) (b : Ball) (h : Good s b) (hst : s ≤ t) : Good t b :=
  ⟨h.1,h.2.trans hst⟩

/-- For every positive tolerance all sufficiently large budgets yield a
    certified 2F1 value ball within that tolerance. -/
theorem hg_value_eventually (a b c z tol : ℚ) (hc : 0 < c) (hz : |z| < 1) (ht : 0 < tol) :
    ∀ᶠ N in atTop, ∃ ball, certify a b c z N = some ball ∧ Good tol ball := by
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hz' : |(z:ℝ)| < 1 := by exact_mod_cast hz
  have ht' : (0:ℝ) < tol := by exact_mod_cast ht
  have hs := HypergeometricArgumentJets.terms_summable (a:ℝ) b c z hc' hz'
  have hr := HypergeometricArgumentJets.ratio_tendsto (a:ℝ) b z
  have hrad := eventual_radius _ _ _ _ hs hr hz' ht'
  have hrat := hr.eventually (Iio_mem_nhds hz')
  filter_upwards [hrad,hrat,eventually_ge_atTop (1:ℕ)] with N hrad hrat hN
  have hN' : 0 < N := by omega
  have hrat' : ratio a b z N < 1 := by
    rw [← cast_ratio] at hrat
    exact_mod_cast (show ((ratio a b z N:ℚ):ℝ) < 1 from hrat)
  refine ⟨(∑ k ∈ Finset.range N, term a b c z k, |term a b c z N|/(1-ratio a b z N)),by simp [certify,hc,hN',hrat'],?_⟩
  change 0 ≤ |term a b c z N|/(1-ratio a b z N) ∧ |term a b c z N|/(1-ratio a b z N) ≤ tol
  refine ⟨div_nonneg (abs_nonneg _) (by linarith),?_⟩
  exact_mod_cast (show ((|term a b c z N|/(1-ratio a b z N):ℚ):ℝ) ≤ tol from by
    push_cast
    rw [cast_term,cast_ratio]
    exact hrad.le)

theorem hg_jet_eventually (a b c z tol : ℚ) (hc : 0 < c) (hz : |z| < 1) (ht : 0 < tol) :
    ∀ᶠ N in atTop, ∃ j, HypergeometricArgumentJets.certifyJet a b c z N = some j ∧ JetGood tol j := by
  let k := a*b/c
  let l := k*((a+1)*(b+1)/(c+1))
  have hk : 0 < tol/(1+|k|) := by positivity
  have hl : 0 < tol/(1+|l|) := by positivity
  filter_upwards [hg_value_eventually a b c z tol hc hz ht,
    hg_value_eventually (a+1) (b+1) (c+1) z (tol/(1+|k|)) (by linarith) hz hk,
    hg_value_eventually (a+2) (b+2) (c+2) z (tol/(1+|l|)) (by linarith) hz hl] with N hv hd hh
  obtain ⟨v,hv,gv⟩ := hv
  obtain ⟨d,hd,gd⟩ := hd
  obtain ⟨h,hh,gh⟩ := hh
  refine ⟨(v,HypergeometricArgumentJets.scaleBall k d,HypergeometricArgumentJets.scaleBall l h),?_,gv,good_scale k tol d ht gd,good_scale l tol h ht gh⟩
  simp [HypergeometricArgumentJets.certifyJet,hz,hv,hd,hh,k,l]

theorem hg_search_complete (a b c z tol : ℚ) (hc : 0 < c) (hz : |z| < 1) (ht : 0 < tol) :
    ∃ budget p, seek (HypergeometricArgumentJets.certifyJet a b c z) tol budget = some p :=
  seek_eventually _ _ (hg_jet_eventually a b c z tol hc hz ht)

open BesselNumericalJets BesselArgumentJets

theorem bessel_ratio_limit (n : ℕ) (z : ℝ) : Tendsto (fun N => baseRatio n N z) atTop (𝓝 0) := by
  have ha : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun N : ℕ => (n:ℝ)+N+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  exact tendsto_const_nhds.div_atTop (ha.atTop_mul_atTop₀ hb)

theorem bessel_base_eventually (n : ℕ) (z tol : ℚ) (ht : 0 < tol) :
    ∀ᶠ N in atTop, ∃ b, certifyBase n N z = some b ∧ Good tol b := by
  have ht' : (0:ℝ) < tol := by exact_mod_cast ht
  have hr := bessel_ratio_limit n (z:ℝ)
  have hrad := eventual_radius _ _ 0 _ (base_summable n z) hr zero_lt_one ht'
  have hrat := hr.eventually (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [hrad,hrat] with N hrad hrat
  have he : ((baseRatio n N z:ℚ):ℝ) = baseRatio n N (z:ℝ) := by simp [baseRatio]
  have hrat' : baseRatio n N z < 1 := by rw [← he] at hrat; exact_mod_cast (show ((baseRatio n N z:ℚ):ℝ) < 1 from hrat)
  refine ⟨(∑ k ∈ Finset.range N, rationalTerm n k z, |rationalTerm n N z|/(1-baseRatio n N z)),by simp [certifyBase,hrat'],?_⟩
  change 0 ≤ |rationalTerm n N z|/(1-baseRatio n N z) ∧ |rationalTerm n N z|/(1-baseRatio n N z) ≤ tol
  refine ⟨div_nonneg (abs_nonneg _) (by linarith),?_⟩
  exact_mod_cast (show ((|rationalTerm n N z|/(1-baseRatio n N z):ℚ):ℝ) ≤ tol from by
    push_cast
    rw [cast_rational_term,he]
    exact hrad.le)

/-- All three Bessel jet radii converge simultaneously, including at zero.
    A common positive budget is apportioned over all six scaled terms. -/
theorem bessel_jet_eventually (s : ℚ) (n : ℕ) (x tol : ℚ) (ht : 0 < tol) :
    ∀ᶠ N in atTop, ∃ j, BesselNumericalJets.certifyJet s n N x = some j ∧ JetGood tol j := by
  let z := s*(x/2)^2
  let p0 := (x/2)^n
  let p1 := (n:ℚ)*(x/2)^(n-1)/2
  let p2 := (n:ℚ)*((n-1:ℕ):ℚ)*(x/2)^(n-2)/4
  let t := s*x/2
  let c := 1+|p0|+|p1|+|p2|+|p0*t|+|2*p1*t+p0*s/2|+|p0*t^2|
  let e := tol/c
  have hc : 0 < c := by dsimp [c]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [bessel_base_eventually n z e he,bessel_base_eventually (n+1) z e he,
    bessel_base_eventually (n+2) z e he] with N h0 h1 h2
  obtain ⟨b0,h0,g0⟩ := h0
  obtain ⟨b1,h1,g1⟩ := h1
  obtain ⟨b2,h2,g2⟩ := h2
  let v := HypergeometricArgumentJets.scaleBall p0 b0
  let d := addBall (HypergeometricArgumentJets.scaleBall p1 b0) (HypergeometricArgumentJets.scaleBall (p0*t) b1)
  let h := addBall (addBall (HypergeometricArgumentJets.scaleBall p2 b0) (HypergeometricArgumentJets.scaleBall (2*p1*t+p0*s/2) b1)) (HypergeometricArgumentJets.scaleBall (p0*t^2) b2)
  refine ⟨(v,d,h),?_,?_⟩
  · dsimp [z] at h0 h1 h2
    simp [BesselNumericalJets.certifyJet,h0,h1,h2,v,d,h,p0,p1,p2,t]
  · have hscale (k : ℚ) (b : Ball) (hb : Good e b) : Good (|k| * e) (HypergeometricArgumentJets.scaleBall k b) :=
      ⟨mul_nonneg (abs_nonneg _) hb.1,mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _)⟩
    have hv := hscale p0 b0 g0
    have hd := good_add _ _ _ _ (hscale p1 b0 g0) (hscale (p0*t) b1 g1)
    have hh := good_add _ _ _ _ (good_add _ _ _ _ (hscale p2 b0 g0) (hscale (2*p1*t+p0*s/2) b1 g1)) (hscale (p0*t^2) b2 g2)
    have hce : c*e = tol := by dsimp [e]; field_simp [hc.ne']
    have hle0 : |p0| ≤ c := by dsimp [c]; linarith [abs_nonneg p1,abs_nonneg p2,abs_nonneg (p0*t),abs_nonneg (2*p1*t+p0*s/2),abs_nonneg (p0*t^2)]
    have hle1 : |p1|+|p0*t| ≤ c := by dsimp [c]; linarith [abs_nonneg p0,abs_nonneg p2,abs_nonneg (2*p1*t+p0*s/2),abs_nonneg (p0*t^2)]
    have hle2 : |p2|+|2*p1*t+p0*s/2|+|p0*t^2| ≤ c := by dsimp [c]; linarith [abs_nonneg p0,abs_nonneg p1,abs_nonneg (p0*t)]
    refine ⟨good_mono _ _ v hv ?_,good_mono _ _ d hd ?_,good_mono _ _ h hh ?_⟩
    · exact (mul_le_mul_of_nonneg_right hle0 he.le).trans_eq hce
    · rw [← add_mul]
      exact (mul_le_mul_of_nonneg_right hle1 he.le).trans_eq hce
    · rw [← add_mul,← add_mul]
      exact (mul_le_mul_of_nonneg_right hle2 he.le).trans_eq hce

theorem bessel_search_complete (s : ℚ) (n : ℕ) (x tol : ℚ) (ht : 0 < tol) :
    ∃ budget p, seek (BesselNumericalJets.certifyJet s n · x) tol budget = some p :=
  seek_eventually _ _ (bessel_jet_eventually s n x tol ht)

end AxiomADResearch.SeriesJetConvergence
