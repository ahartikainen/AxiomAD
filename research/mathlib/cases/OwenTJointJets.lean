module
public import GaussianInverseJetSearch

@[expose] public section

namespace AxiomADResearch.OwenTJointJets
open Filter Set RationalQuadrature IntervalConvergence OwenTReference OwenTNumericalJets OwenTConvergence
open scoped Topology
set_option maxHeartbeats 800000

abbrev Point := ℝ × ℝ
noncomputable def joint (p : Point) : ℝ := value p.1 p.2
noncomputable def coordH (g : Point → ℝ) (p : Point) : ℝ := fderiv ℝ g p (1,0)
noncomputable def coordA (g : Point → ℝ) (p : Point) : ℝ := fderiv ℝ g p (0,1)

/-- The basis evaluations of a genuine Fréchet derivative agree with
one-dimensional restrictions. The hypotheses do not assume equality of
mixed partials or identify coordinate derivatives with a joint derivative. -/
theorem restrict_h (g : Point → ℝ) (h a : ℝ) (hg : DifferentiableAt ℝ g (h,a)) :
    HasDerivAt (fun t => g (t,a)) (coordH g (h,a)) h := by
  have hs : HasDerivAt (fun t : ℝ => (t,a)) (1,0) h := by
    simpa using (((hasFDerivAt_id h).prodMk (hasFDerivAt_const a h)).hasDerivAt)
  exact hg.hasFDerivAt.comp_hasDerivAt h hs

theorem restrict_a (g : Point → ℝ) (h a : ℝ) (hg : DifferentiableAt ℝ g (h,a)) :
    HasDerivAt (fun t => g (h,t)) (coordA g (h,a)) a := by
  have hs : HasDerivAt (fun t : ℝ => (h,t)) (0,1) a := by
    simpa using (((hasFDerivAt_const h a).prodMk (hasFDerivAt_id a)).hasDerivAt)
  exact hg.hasFDerivAt.comp_hasDerivAt a hs

theorem linear_basis (L : Point →L[ℝ] ℝ) (v : Point) :
    L v = v.1 * L (1,0) + v.2 * L (0,1) := by
  have he : v = v.1 • ((1,0):Point) + v.2 • ((0,1):Point) := by
    ext <;> simp
  conv_lhs => rw [he]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

noncomputable def pairLin (a b : ℝ) : Point →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem pair_lin_apply (a b : ℝ) (v : Point) : pairLin a b v = a*v.1+b*v.2 := by
  simp [pairLin,smul_eq_mul]

theorem derivative_from_basis (g : Point → ℝ) (p : Point) (hg : DifferentiableAt ℝ g p) :
    HasFDerivAt g (pairLin (coordH g p) (coordA g p)) p := by
  have he : fderiv ℝ g p = pairLin (coordH g p) (coordA g p) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [pair_lin_apply,linear_basis]
    unfold coordH coordA
    ring
  rw [← he]
  exact hg.hasFDerivAt

theorem joint_differentiable : Differentiable ℝ joint :=
  (value_joint_smooth 2).differentiable (by norm_num)

theorem coord_h_differentiable : Differentiable ℝ (coordH joint) := by
  have hc : ContDiff ℝ 1 (fderiv ℝ joint) := (value_joint_smooth 2).fderiv_right (by norm_num)
  exact (hc.clm_apply (contDiff_const (c := ((1,0):Point)))).differentiable (by norm_num)

theorem coord_a_differentiable : Differentiable ℝ (coordA joint) := by
  have hc : ContDiff ℝ 1 (fderiv ℝ joint) := (value_joint_smooth 2).fderiv_right (by norm_num)
  exact (hc.clm_apply (contDiff_const (c := ((0,1):Point)))).differentiable (by norm_num)

theorem h_coordinate (h a : ℝ) : coordH joint (h,a) = deriv (fun t => value t a) h :=
  (restrict_h joint h a (joint_differentiable _)).deriv.symm

theorem a_coordinate (h a : ℝ) : coordA joint (h,a) = deriv (value h) a :=
  (restrict_a joint h a (joint_differentiable _)).deriv.symm

theorem hh_coordinate (h a : ℝ) : coordH (coordH joint) (h,a) = deriv (deriv (fun t => value t a)) h := by
  rw [← (restrict_h (coordH joint) h a (coord_h_differentiable _)).deriv]
  congr 1
  funext t
  exact h_coordinate t a

theorem ha_coordinate (h a : ℝ) : coordA (coordH joint) (h,a) = deriv (fun t => deriv (fun s => value s t) h) a := by
  rw [← (restrict_a (coordH joint) h a (coord_h_differentiable _)).deriv]
  congr 1
  funext t
  exact h_coordinate h t

theorem ah_coordinate (h a : ℝ) : coordH (coordA joint) (h,a) = deriv (fun t => deriv (value t) a) h := by
  rw [← (restrict_h (coordA joint) h a (coord_a_differentiable _)).deriv]
  congr 1
  funext t
  exact a_coordinate t a

theorem aa_coordinate (h a : ℝ) : coordA (coordA joint) (h,a) = deriv (deriv (value h)) a := by
  rw [← (restrict_a (coordA joint) h a (coord_a_differentiable _)).deriv]
  congr 1
  funext t
  exact a_coordinate h t

theorem mixed_equal (h a : ℝ) : coordA (coordH joint) (h,a) = coordH (coordA joint) (h,a) := by
  rw [ha_coordinate,ah_coordinate,(value_ha_deriv h a).deriv,(value_ah_deriv h a).deriv]

theorem joint_gradient (p : Point) : HasFDerivAt joint (pairLin (coordH joint p) (coordA joint p)) p :=
  derivative_from_basis _ _ (joint_differentiable p)

theorem joint_hessian (p : Point) :
    HasFDerivAt (fun q => (coordH joint q,coordA joint q))
      ((pairLin (coordH (coordH joint) p) (coordA (coordH joint) p)).prod
       (pairLin (coordH (coordA joint) p) (coordA (coordA joint) p))) p :=
  (derivative_from_basis _ _ (coord_h_differentiable p)).prodMk
    (derivative_from_basis _ _ (coord_a_differentiable p))

/-- The existing adaptive evaluator now certifies the actual joint gradient
and all entries of the derivative of that gradient. -/
theorem joint_certificate (n : ℕ) (h a : Interval) (x y : ℝ) (hx : Encloses h x) (hy : Encloses a y) :
    let j := certifyAdaptive n h a
    let p : Point := (x,y)
    Encloses j.value (joint p) ∧ Encloses j.h (coordH joint p) ∧ Encloses j.a (coordA joint p) ∧
    Encloses j.hh (coordH (coordH joint) p) ∧ Encloses j.ha (coordA (coordH joint) p) ∧
    Encloses j.ha (coordH (coordA joint) p) ∧ Encloses j.aa (coordA (coordA joint) p) := by
  dsimp only
  rw [h_coordinate,a_coordinate,hh_coordinate,ha_coordinate,ah_coordinate,aa_coordinate]
  exact adaptive_sound n h a x y hx hy

/-- JVP and HVP for arbitrary rational direction, including zero and mixed
signs, without assumptions of independence between coordinate curves. -/
def jvpBox (j : Jet) (vh va : ℚ) : Interval := plus (scale vh j.h) (scale va j.a)
def hvpBox (j : Jet) (vh va : ℚ) : Interval × Interval :=
  (plus (scale vh j.hh) (scale va j.ha),plus (scale vh j.ha) (scale va j.aa))

theorem jvp_sound (n : ℕ) (h a : Interval) (x y : ℝ) (hx : Encloses h x) (hy : Encloses a y) (vh va : ℚ) :
    Encloses (jvpBox (certifyAdaptive n h a) vh va) (fderiv ℝ joint (x,y) (vh,va)) := by
  have hs := joint_certificate n h a x y hx hy
  rw [(joint_gradient (x,y)).fderiv,pair_lin_apply]
  convert plus_sound _ _ _ _ (scale_sound vh _ _ hs.2.1) (scale_sound va _ _ hs.2.2.1) using 1 <;> first | rfl | ring

theorem hvp_sound (n : ℕ) (h a : Interval) (x y : ℝ) (hx : Encloses h x) (hy : Encloses a y) (vh va : ℚ) :
    let j := hvpBox (certifyAdaptive n h a) vh va
    let hv := fderiv ℝ (fun q => (coordH joint q,coordA joint q)) (x,y) (vh,va)
    Encloses j.1 hv.1 ∧ Encloses j.2 hv.2 := by
  dsimp only
  have hs := joint_certificate n h a x y hx hy
  rw [(joint_hessian (x,y)).fderiv,ContinuousLinearMap.prod_apply]
  simp only [pair_lin_apply]
  constructor
  · convert plus_sound _ _ _ _ (scale_sound vh _ _ hs.2.2.2.1) (scale_sound va _ _ hs.2.2.2.2.1) using 1 <;> first | rfl | ring
  · convert plus_sound _ _ _ _ (scale_sound vh _ _ hs.2.2.2.2.2.1) (scale_sound va _ _ hs.2.2.2.2.2.2) using 1 <;> first | rfl | ring

/-- Actual directional enclosures converge for each fixed rational input and
 direction. A fixed componentwise tolerance alone is not sufficient for a
 large direction, so the adaptive admission below checks the contracted boxes. -/
theorem jvp_tight (h a vh va : ℚ) :
    Tight atTop (fun n => jvpBox (certifyAdaptive n (point h) (point a)) vh va)
      (fderiv ℝ joint (h,a) (vh,va)) := by
  obtain ⟨_,hh,ha,_,_,_⟩ := adaptive_tight h a
  rw [(joint_gradient (h,a)).fderiv,pair_lin_apply,h_coordinate,a_coordinate]
  have he := plus_tight atTop _ _ _ _ (scale_tight atTop vh _ _ hh) (scale_tight atTop va _ _ ha)
  convert he using 1 <;> first | rfl | ring

theorem hvp_tight (h a vh va : ℚ) :
    let v := fderiv ℝ (fun q => (coordH joint q,coordA joint q)) (h,a) (vh,va)
    Tight atTop (fun n => (hvpBox (certifyAdaptive n (point h) (point a)) vh va).1) v.1 ∧
    Tight atTop (fun n => (hvpBox (certifyAdaptive n (point h) (point a)) vh va).2) v.2 := by
  obtain ⟨_,_,_,hh,hha,haa⟩ := adaptive_tight h a
  dsimp only
  rw [(joint_hessian (h,a)).fderiv,ContinuousLinearMap.prod_apply]
  simp only [pair_lin_apply,hh_coordinate,ha_coordinate,← mixed_equal (h:ℝ) (a:ℝ),ha_coordinate,aa_coordinate]
  constructor
  · have he := plus_tight atTop _ _ _ _ (scale_tight atTop vh _ _ hh) (scale_tight atTop va _ _ hha)
    convert he using 1 <;> first | rfl | ring
  · have he := plus_tight atTop _ _ _ _ (scale_tight atTop vh _ _ hha) (scale_tight atTop va _ _ haa)
    convert he using 1 <;> first | rfl | ring

abbrev DirectionJet := Interval × Interval × Interval

def directionJet (n : ℕ) (h a vh va : ℚ) : DirectionJet :=
  let j := certifyAdaptive n (point h) (point a)
  (jvpBox j vh va,(hvpBox j vh va).1,(hvpBox j vh va).2)

def directionAuto (h a vh va tol : ℚ) (fuel : ℕ) : Option (ℕ × DirectionJet) :=
  AdaptiveInverse.seek (fun n => some (directionJet n h a vh va))
    (GaussianInverseJetSearch.GoodJet tol) fuel

theorem direction_sound (n : ℕ) (h a vh va : ℚ) :
    let j := directionJet n h a vh va
    let v := fderiv ℝ (fun q => (coordH joint q,coordA joint q)) (h,a) (vh,va)
    Encloses j.1 (fderiv ℝ joint (h,a) (vh,va)) ∧ Encloses j.2.1 v.1 ∧ Encloses j.2.2 v.2 := by
  exact ⟨jvp_sound n _ _ _ _ (point_sound h) (point_sound a) vh va,
    hvp_sound n _ _ _ _ (point_sound h) (point_sound a) vh va⟩

theorem direction_auto_sound (h a vh va tol : ℚ) (fuel n : ℕ) (j : DirectionJet)
    (ha : directionAuto h a vh va tol fuel = some (n,j)) :
    let v := fderiv ℝ (fun q => (coordH joint q,coordA joint q)) (h,a) (vh,va)
    Encloses j.1 (fderiv ℝ joint (h,a) (vh,va)) ∧ Encloses j.2.1 v.1 ∧ Encloses j.2.2 v.2 ∧
    GaussianInverseJetSearch.GoodJet tol j = true := by
  obtain ⟨_,he,hg⟩ := AdaptiveInverse.seek_sound _ _ _ _ _ ha
  have he' : directionJet n h a vh va = j := Option.some.inj he
  subst j
  exact ⟨(direction_sound n h a vh va).1,(direction_sound n h a vh va).2.1,
    (direction_sound n h a vh va).2.2,hg⟩

theorem direction_auto_eventual (h a vh va tol : ℚ) (ht : 0 < tol) :
    ∃ fuel n j, directionAuto h a vh va tol fuel = some (n,j) := by
  let v := fderiv ℝ (fun q => (coordH joint q,coordA joint q)) (h,a) (vh,va)
  have h0 := GaussianInverseJetSearch.narrow_eventual (fun n => (directionJet n h a vh va).1) _
    (jvp_tight h a vh va) (fun n => (direction_sound n h a vh va).1) tol ht
  have h1 := GaussianInverseJetSearch.narrow_eventual (fun n => (directionJet n h a vh va).2.1) v.1
    (hvp_tight h a vh va).1 (fun n => (direction_sound n h a vh va).2.1) tol ht
  have h2 := GaussianInverseJetSearch.narrow_eventual (fun n => (directionJet n h a vh va).2.2) v.2
    (hvp_tight h a vh va).2 (fun n => (direction_sound n h a vh va).2.2) tol ht
  have he : ∀ᶠ n in atTop, GaussianInverseJetSearch.GoodJet tol (directionJet n h a vh va) = true := by
    filter_upwards [h0,h1,h2] with n hn0 hn1 hn2
    simp [GaussianInverseJetSearch.GoodJet,hn0,hn1,hn2]
  obtain ⟨n,hn⟩ := he.exists
  obtain ⟨r,hr⟩ := AdaptiveInverse.seek_complete (fun n => some (directionJet n h a vh va))
    (GaussianInverseJetSearch.GoodJet tol) n n _ le_rfl rfl hn
  exact ⟨n,r.1,r.2,hr⟩

end AxiomADResearch.OwenTJointJets
