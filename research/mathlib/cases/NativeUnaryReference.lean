module
public import ScalarJetReference
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace AxiomADResearch.NativeUnaryReference
open RationalQuadrature RationalLogBounds ScalarJetReference Filter Set Real
open scoped Topology
set_option maxHeartbeats 1500000

/-- The seven unary instructions currently implemented by both Rust executors. -/
inductive Op where
  | neg | square | exp | log | inv | softplus | sigmoid
  deriving Repr, DecidableEq

noncomputable def logistic (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)
noncomputable def softplus (x : ℝ) : ℝ := Real.log (1 + Real.exp x)

noncomputable def denote : Op → ℝ → ℝ
  | .neg => fun x => -x
  | .square => fun x => x^2
  | .exp => Real.exp
  | .log => Real.log
  | .inv => fun x => 1/x
  | .softplus => softplus
  | .sigmoid => logistic

def valid : Op → ℝ → Prop
  | .log => fun x => 0 < x
  | .inv => fun x => x ≠ 0
  | _ => fun _ => True

noncomputable def slope : Op → ℝ → ℝ
  | .neg => fun _ => -1
  | .square => fun x => 2*x
  | .exp => Real.exp
  | .log => fun x => 1/x
  | .inv => fun x => -(1/x)^2
  | .softplus => logistic
  | .sigmoid => fun x => logistic x * (1-logistic x)

noncomputable def curvature : Op → ℝ → ℝ
  | .neg => fun _ => 0
  | .square => fun _ => 2
  | .exp => Real.exp
  | .log => fun x => -(1/x)^2
  | .inv => fun x => 2*(1/x)^3
  | .softplus => fun x => logistic x * (1-logistic x)
  | .sigmoid => fun x => logistic x * (1-logistic x) * ((1-logistic x)-logistic x)

theorem logistic_derivative (x : ℝ) :
    HasDerivAt logistic (logistic x * (1-logistic x)) x := by
  have hd : 1 + Real.exp x ≠ 0 := by positivity
  have h := (Real.hasDerivAt_exp x).div ((hasDerivAt_const x (1:ℝ)).add (Real.hasDerivAt_exp x)) hd
  convert h using 1
  · funext y; rfl
  · unfold logistic; change _ = (Real.exp x * (1+Real.exp x)-Real.exp x*(0+Real.exp x))/(1+Real.exp x)^2
    field_simp [hd]
    ; ring

theorem softplus_derivative (x : ℝ) : HasDerivAt softplus (logistic x) x := by
  have hd : 1 + Real.exp x ≠ 0 := by positivity
  have h := ((hasDerivAt_const x (1:ℝ)).add (Real.hasDerivAt_exp x)).log hd
  convert h using 1
  · funext y; rfl
  · simp [logistic,div_eq_mul_inv]

theorem first_sound (o : Op) (x : ℝ) (hx : valid o x) : HasDerivAt (denote o) (slope o x) x := by
  cases o with
  | neg =>
    convert (hasDerivAt_id x).neg using 1
    · rfl
    · rfl
  | square =>
    convert (hasDerivAt_id x).pow 2 using 1
    · rfl
    · norm_num [slope]
  | exp => exact Real.hasDerivAt_exp x
  | log => simpa [denote,slope,one_div] using Real.hasDerivAt_log (ne_of_gt hx)
  | inv =>
    have h := (hasDerivAt_inv hx)
    convert h using 1
    · funext y; simp [denote,one_div]
    · simp [slope,one_div,inv_pow]
  | softplus => exact softplus_derivative x
  | sigmoid => exact logistic_derivative x

theorem slope_sound (o : Op) (x : ℝ) (hx : valid o x) : HasDerivAt (slope o) (curvature o x) x := by
  cases o with
  | neg => exact hasDerivAt_const x (-1:ℝ)
  | square => simpa [slope,curvature] using (hasDerivAt_id x).const_mul 2
  | exp => exact Real.hasDerivAt_exp x
  | log =>
    have h := hasDerivAt_inv (ne_of_gt hx)
    convert h using 1
    · funext y; simp [slope,one_div]
    · simp [curvature,one_div,inv_pow]
  | inv =>
    have h := ((hasDerivAt_inv hx).pow 2).neg
    convert h using 1
    · funext y; simp [slope,one_div]
    · simp [curvature,one_div,inv_pow]; ring
  | softplus => exact logistic_derivative x
  | sigmoid =>
    have hp := logistic_derivative x
    have h := hp.mul ((hasDerivAt_const x (1:ℝ)).sub hp)
    convert h using 1
    · rfl
    · change logistic x * (1-logistic x) * ((1-logistic x)-logistic x) = _
      change _ = logistic x * (1-logistic x) * (1-logistic x) + logistic x*(0-logistic x*(1-logistic x))
      ring

theorem valid_local (o : Op) (x : ℝ) (hx : valid o x) : ∀ᶠ y in 𝓝 x, valid o y := by
  cases o with
  | log => exact Ioi_mem_nhds hx
  | inv => exact isOpen_ne.mem_nhds hx
  | _ => exact Eventually.of_forall (fun _ => trivial)

theorem unary_jet (o : Op) (x : ℝ) (hx : valid o x) :
    IsJet (denote o) x ⟨denote o x,slope o x,curvature o x⟩ :=
  jet_of_field _ _ _ _ ((valid_local o x hx).mono fun y hy => first_sound o y hy) (slope_sound o x hx)

/-- Actual derivative of the seeded pullback along a parameter curve.
    This distinguishes HVPs from a changing reverse seed. -/
theorem seeded_pullback_derivative (o : Op) (x dx w dw t : ℝ)
    (g seed : ℝ → ℝ) (hx : valid o x) (hg : g t = x) (hw : seed t = w)
    (hd : HasDerivAt g dx t) (hs : HasDerivAt seed dw t) :
    HasDerivAt (fun u => seed u * deriv (denote o) (g u))
      (dw * slope o x + w * dx * curvature o x) t := by
  have j := unary_jet o x hx
  have hj : HasDerivAt (deriv (denote o)) (curvature o x) (g t) := by
    rw [hg]; exact j.second_deriv
  have h := hs.mul (hj.comp t hd)
  -- The product rule needs the actual derivative, not a local approximation.
  convert h using 1
  · rfl
  · change _ = dw * deriv (denote o) (g t) + seed t * (curvature o x * dx)
    rw [hg,hw,j.first_deriv.deriv]
    ring

/-- The exact-real counterpart of the two stable tails in Rust. -/
noncomputable def tail (x : ℝ) := Real.exp (-|x|)

theorem tail_nonneg (x : ℚ) (n : ℕ) : 0 ≤ (expPoint (-|x|) n).lo := by
  unfold expPoint smallExp
  dsimp only
  positivity

theorem stable_p (x : ℝ) :
    (if 0 ≤ x then 1/(1+tail x) else tail x/(1+tail x)) = logistic x := by
  have h : Real.exp x ≠ 0 := (Real.exp_pos _).ne'
  have hd : 1 + Real.exp x ≠ 0 := by positivity
  by_cases hx : 0 ≤ x
  · simp [hx,tail,abs_of_nonneg hx,Real.exp_neg,logistic]
    field_simp [h,hd] ; ring
  · simp [hx,tail,abs_of_neg (lt_of_not_ge hx),logistic]

theorem stable_q (x : ℝ) :
    (if 0 ≤ x then tail x/(1+tail x) else 1/(1+tail x)) = 1-logistic x := by
  have h : 0 < 1+tail x := by unfold tail; positivity
  have hp := stable_p x
  rw [← hp]
  split <;> field_simp [h.ne'] <;> ring

theorem stable_softplus (x : ℝ) : max x 0 + Real.log (1+tail x) = softplus x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx,tail,abs_of_nonneg hx,Real.exp_neg,softplus]
    have he : 0 < Real.exp x := Real.exp_pos _
    have h : 1 + (Real.exp x)⁻¹ = (1+Real.exp x)/Real.exp x := by field_simp ; ring
    rw [h,Real.log_div (by positivity) he.ne',Real.log_exp]
    ring
  · simp [max_eq_right (le_of_not_ge hx),tail,abs_of_neg (lt_of_not_ge hx),softplus]

def pq (x : ℚ) (n : ℕ) : Interval × Interval :=
  let e := expPoint (-|x|) n
  let r := positiveInv (plus (point 1) e)
  if 0 ≤ x then (r,product e r) else (product e r,r)

theorem pq_sound (x : ℚ) (n : ℕ) : Encloses (pq x n).1 (logistic x) ∧ Encloses (pq x n).2 (1-logistic x) := by
  have he := exp_point_sound (-|x|) n
  have hr := positive_inv_sound _ _ (plus_sound _ _ _ _ (point_sound 1) he) (by
    unfold plus point; dsimp only; linarith [tail_nonneg x n])
  have hp := product_sound _ _ _ _ he hr
  rw [← stable_q (x:ℝ),← stable_p (x:ℝ)]
  unfold pq
  by_cases hx : 0 ≤ x
  · have hx' : 0 ≤ (x:ℝ) := by exact_mod_cast hx
    simpa [hx,hx',tail,div_eq_mul_inv] using And.intro hr hp
  · have hx' : ¬ 0 ≤ (x:ℝ) := by exact_mod_cast hx
    simpa [hx,hx',tail,div_eq_mul_inv] using And.intro hp hr

/-- Independent exact rational reference; no native output is used to choose an enclosure. -/
def reference (o : Op) (x : ℚ) (n : ℕ) : Option (ScalarJet Interval) :=
  match o with
  | .neg => some ⟨point (-x),point (-1),point 0⟩
  | .square => some ⟨point (x^2),point (2*x),point 2⟩
  | .exp => let e := expPoint x n; some ⟨e,e,e⟩
  | .log => if 0 < x then some ⟨logPoint x n,point (1/x),point (-(1/x)^2)⟩ else none
  | .inv => if x ≠ 0 then some ⟨point (1/x),point (-(1/x)^2),point (2*(1/x)^3)⟩ else none
  | .softplus => do
    let l ← logInterval (plus (point 1) (expPoint (-|x|) n)) n
    let (p,q) := pq x n
    pure ⟨plus (point (max x 0)) l,p,product p q⟩
  | .sigmoid =>
    let (p,q) := pq x n
    let s := product p q
    some ⟨p,s,product s (plus q (neg p))⟩

theorem reference_sound (o : Op) (x : ℚ) (n : ℕ) (b : ScalarJet Interval)
    (h : reference o x n = some b) : valid o x ∧ b.encloses ⟨denote o x,slope o x,curvature o x⟩ := by
  cases o with
  | neg =>
    simp [reference] at h; subst b
    refine ⟨trivial,?_,?_,?_⟩ <;> simp [denote,slope,curvature,Encloses,point]
  | square =>
    simp [reference] at h; subst b
    refine ⟨trivial,?_,?_,?_⟩ <;> simp [denote,slope,curvature,Encloses,point]
  | exp =>
    simp [reference] at h; subst b
    exact ⟨trivial,exp_point_sound x n,exp_point_sound x n,exp_point_sound x n⟩
  | log =>
    by_cases hx : 0 < x
    · simp [reference,hx] at h; subst b
      refine ⟨show 0 < (x:ℝ) by exact_mod_cast hx,log_point_sound x n hx,?_,?_⟩ <;> simp [slope,curvature,Encloses,point]
    · simp [reference,hx] at h
  | inv =>
    by_cases hx : x ≠ 0
    · simp [reference,hx] at h; subst b
      refine ⟨show (x:ℝ) ≠ 0 by exact_mod_cast hx,?_,?_,?_⟩ <;> simp [denote,slope,curvature,Encloses,point]
    · simp [reference,hx] at h
  | softplus =>
    obtain ⟨l,hl,hh⟩ := Option.bind_eq_some_iff.mp h
    simp [Option.pure_def] at hh
    subst b
    have he := exp_point_sound (-|x|) n
    have hlog := (log_interval_sound _ _ n l (plus_sound _ _ _ _ (point_sound 1) he) hl).2
    have hp := pq_sound x n
    refine ⟨trivial,?_,hp.1,product_sound _ _ _ _ hp.1 hp.2⟩
    have hv := plus_sound _ _ _ _ (point_sound (max x 0)) hlog
    simpa [denote,← stable_softplus (x:ℝ),tail] using hv
  | sigmoid =>
    simp [reference] at h; subst b
    have hp := pq_sound x n
    have hs := product_sound _ _ _ _ hp.1 hp.2
    exact ⟨trivial,hp.1,hs,product_sound _ _ _ _ hs (plus_sound _ _ _ _ hp.2 (neg_sound _ _ hp.1))⟩

end AxiomADResearch.NativeUnaryReference
