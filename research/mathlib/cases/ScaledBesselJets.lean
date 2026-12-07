module
public import BesselKNumericalJets
public import SeriesJetConvergence

@[expose] public section

namespace AxiomADResearch.ScaledBesselJets
open RationalQuadrature
open Filter Set
open scoped Topology
set_option maxHeartbeats 600000

noncomputable def scaled (l : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (l*x)*f x

theorem scale_derivative (l : ℝ) (f : ℝ → ℝ) (x d : ℝ) (hd : HasDerivAt f d x) :
    HasDerivAt (scaled l f) (Real.exp (l*x)*(d+l*f x)) x := by
  have h := (((hasDerivAt_id x).const_mul l).exp).mul hd
  convert h using 1
  · rfl
  · simp only [id_eq,mul_one]
    ring

theorem scale_second_derivative (l : ℝ) (f : ℝ → ℝ) (x h : ℝ)
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hh : HasDerivAt (deriv f) h x) :
    HasDerivAt (deriv (scaled l f))
      (Real.exp (l*x)*(h+2*l*deriv f x+l^2*f x)) x := by
  have hx := hd.self_of_nhds
  have h' := (((hasDerivAt_id x).const_mul l).exp).mul
    (hh.add (hx.hasDerivAt.const_mul l))
  have he : HasDerivAt (fun y => Real.exp (l*y)*(deriv f y+l*f y))
      (Real.exp (l*x)*(h+2*l*deriv f x+l^2*f x)) x := by
    convert h' using 1
    · rfl
    · simp only [id_eq,mul_one,Pi.add_apply]
      ring
  apply he.congr_of_eventuallyEq
  filter_upwards [hd] with y hy
  exact (scale_derivative l f y (deriv f y) hy.hasDerivAt).deriv

/-- The exponentially scaled modified I reference on nonnegative arguments.
    The analytic extension uses exp(-x) also on negative arguments; it is not
    the conventional exp(-abs x) scaling there. -/
noncomputable def scaledI (n : ℕ) := scaled (-1) (BesselSeriesCertificates.value 1 n)

/-- The exponentially scaled modified K reference on strictly positive arguments. -/
noncomputable def scaledK (nu : ℝ) := scaled 1 (BesselKReference.value nu)

theorem scaled_i_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (scaledI n) (Real.exp (-x)*(deriv (BesselSeriesCertificates.value 1 n) x-
      BesselSeriesCertificates.value 1 n x)) x := by
  have h := BesselArgumentJets.value_derivative 1 n x
  convert scale_derivative (-1) _ x _ h using 1
  · rfl
  · rw [h.deriv]
    ring_nf

theorem scaled_i_second_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (scaledI n)) (Real.exp (-x)*(deriv (deriv (BesselSeriesCertificates.value 1 n)) x-
      2*deriv (BesselSeriesCertificates.value 1 n) x+BesselSeriesCertificates.value 1 n x)) x := by
  have h := BesselArgumentJets.value_second_derivative 1 n x
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (BesselSeriesCertificates.value 1 n) y :=
    Eventually.of_forall fun y => (BesselArgumentJets.value_derivative 1 n y).differentiableAt
  convert scale_second_derivative (-1) _ x _ hd h using 1
  · rfl
  · rw [h.deriv]
    ring_nf

theorem scaled_k_derivative (nu x : ℝ) (hx : 0 < x) :
    HasDerivAt (scaledK nu) (Real.exp x*(deriv (BesselKReference.value nu) x+BesselKReference.value nu x)) x := by
  have h := BesselKReference.value_derivative nu x hx
  convert scale_derivative 1 _ x _ h using 1
  · rfl
  · rw [h.deriv]
    ring_nf

theorem scaled_k_second_derivative (nu x : ℝ) (hx : 0 < x) :
    HasDerivAt (deriv (scaledK nu)) (Real.exp x*(deriv (deriv (BesselKReference.value nu)) x+
      2*deriv (BesselKReference.value nu) x+BesselKReference.value nu x)) x := by
  have h := BesselKReference.value_second_derivative nu x hx
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (BesselKReference.value nu) y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (BesselKReference.value_derivative nu y hy).differentiableAt
  convert scale_second_derivative 1 _ x _ hd h using 1
  · rfl
  · rw [h.deriv]
    ring_nf

/-- Convert a certified center-radius pair to a rational endpoint interval. -/
def ballInterval (b : ℚ × ℚ) : Interval := ⟨b.1-b.2,b.1+b.2⟩

theorem ball_interval_sound (b : ℚ × ℚ) (x : ℝ) (h : HypergeometricArgumentJets.Encloses b x) :
    Encloses (ballInterval b) x := by
  unfold HypergeometricArgumentJets.Encloses at h
  rw [abs_le] at h
  unfold Encloses ballInterval
  push_cast
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

/-- An exact-rational scaling transformation. This is a reference, not a
    bounded-storage implementation or a numerical cancellation guarantee. -/
def scaleJet (l x : ℚ) (budget : ℕ) (v d h : Interval) : Interval × Interval × Interval :=
  let e := expPoint (l*x) budget
  (product e v,product e (plus d (scale l v)),
    product e (plus (plus h (scale (2*l) d)) (scale (l^2) v)))

theorem scale_jet_sound (l x : ℚ) (budget : ℕ) (v d h : Interval) (f : ℝ → ℝ)
    (hv : Encloses v (f x)) (hd : Encloses d (deriv f x))
    (hh : Encloses h (deriv (deriv f) x))
    (hf : ∀ᶠ y in 𝓝 (x:ℝ), DifferentiableAt ℝ f y)
    (hff : DifferentiableAt ℝ (deriv f) x) :
    Encloses (scaleJet l x budget v d h).1 (scaled l f x) ∧
    Encloses (scaleJet l x budget v d h).2.1 (deriv (scaled l f) x) ∧
    Encloses (scaleJet l x budget v d h).2.2 (deriv (deriv (scaled l f)) x) := by
  have e := exp_point_sound (l*x) budget
  push_cast at e
  rw [(scale_derivative (l:ℝ) f x _ hf.self_of_nhds.hasDerivAt).deriv,
    (scale_second_derivative (l:ℝ) f x _ hf hff.hasDerivAt).deriv]
  refine ⟨product_sound _ _ _ _ e hv,product_sound _ _ _ _ e (plus_sound _ _ _ _ hd (scale_sound _ _ _ hv)),?_⟩
  have s := scale_sound (2*l) d _ hd
  have t := scale_sound (l^2) v _ hv
  push_cast at s t
  exact product_sound _ _ _ _ e (plus_sound _ _ _ _ (plus_sound _ _ _ _ hh s) t)

def certifyScaledI (n N : ℕ) (x : ℚ) (budget : ℕ) : Option (Interval × Interval × Interval) := do
  if x < 0 then none else
    let (v,d,h) ← BesselNumericalJets.certifyJet 1 n N x
    pure (scaleJet (-1) x budget (ballInterval v) (ballInterval d) (ballInterval h))

theorem certify_scaled_i_sound (n N : ℕ) (x : ℚ) (budget : ℕ) (v d h : Interval)
    (he : certifyScaledI n N x budget = some (v,d,h)) :
    Encloses v (scaledI n x) ∧ Encloses d (deriv (scaledI n) x) ∧ Encloses h (deriv (deriv (scaledI n)) x) := by
  unfold certifyScaledI at he
  split at he
  next _ => contradiction
  next _ =>
    obtain ⟨⟨a,b,c⟩,ha,he⟩ := Option.bind_eq_some_iff.mp he
    simp only [Option.pure_def,Option.some.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    obtain ⟨hv,hd,hh⟩ := BesselNumericalJets.certify_jet_sound _ _ _ _ _ _ _ ha
    simp only [Rat.cast_one] at hv hd hh
    simpa only [scaledI,Rat.cast_neg,Rat.cast_one,scaleJet] using scale_jet_sound (-1) x budget _ _ _ (BesselSeriesCertificates.value 1 n)
      (ball_interval_sound _ _ hv) (ball_interval_sound _ _ hd) (ball_interval_sound _ _ hh)
      (Eventually.of_forall fun y => (BesselArgumentJets.value_derivative 1 n y).differentiableAt)
      (BesselArgumentJets.value_second_derivative 1 n x).differentiableAt

def certifyScaledK (nu x T L : ℚ) (cells n cap : ℕ) : Option (Interval × Interval × Interval) := do
  let (v,d,h) ← BesselKNumericalJets.certifyJet nu x T L cells n cap
  pure (scaleJet 1 x n v d h)

theorem certify_scaled_k_sound (nu x T L : ℚ) (cells n cap : ℕ) (v d h : Interval)
    (he : certifyScaledK nu x T L cells n cap = some (v,d,h)) :
    0 < (x:ℝ) ∧ Encloses v (scaledK nu x) ∧ Encloses d (deriv (scaledK nu) x) ∧
      Encloses h (deriv (deriv (scaledK nu)) x) := by
  obtain ⟨⟨a,b,c⟩,ha,he⟩ := Option.bind_eq_some_iff.mp he
  simp only [Option.pure_def,Option.some.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  obtain ⟨hx,hv,hd,hh⟩ := BesselKNumericalJets.certify_jet_sound _ _ _ _ _ _ _ _ _ _ ha
  have hf : ∀ᶠ y in 𝓝 (x:ℝ), DifferentiableAt ℝ (BesselKReference.value nu) y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (BesselKReference.value_derivative _ _ hy).differentiableAt
  refine ⟨hx, ?_⟩
  simpa only [scaledK,Rat.cast_one,scaleJet] using scale_jet_sound 1 x n a b c (BesselKReference.value nu) hv hd hh hf (BesselKReference.value_second_derivative _ _ hx).differentiableAt

end AxiomADResearch.ScaledBesselJets
