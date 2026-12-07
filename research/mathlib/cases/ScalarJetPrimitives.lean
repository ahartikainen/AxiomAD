import ScalarJetAlgebra
import CertifiedBisection
import InverseFunctionDerivatives
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace AxiomADResearch.ScalarJetPrimitives
open ScalarJetAlgebra BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates
open SignedIntervalCertificates CertifiedBisection TrigRangeCertificates InverseTrigCertificates
open Real Filter Set
open scoped Topology
set_option maxHeartbeats 600000

def constantBounds (a : Bounds) : ScalarJet Bounds := ⟨a,point 0,point 0⟩
noncomputable def constantExact (c : ℝ) : ScalarJet ℝ := ⟨c,0,0⟩
def inputBounds (a : Bounds) : ScalarJet Bounds := ⟨a,point 1,point 0⟩
noncomputable def inputExact (x : ℝ) : ScalarJet ℝ := ⟨x,1,0⟩

theorem constant_jet (c x : ℝ) : IsJet (fun _ => c) x (constantExact c) := by
  apply jet_of_field (d := fun _ => 0)
  · exact Eventually.of_forall fun y => hasDerivAt_const y c
  · exact hasDerivAt_const x 0

theorem constant_bounds_sound (a : Bounds) (c : ℝ) (h : a.encloses c) :
    (constantBounds a).encloses (constantExact c) := ⟨h,by exact_mod_cast point_sound 0,by exact_mod_cast point_sound 0⟩

theorem input_jet (x : ℝ) : IsJet id x (inputExact x) := by
  apply jet_of_field (d := fun _ => 1)
  · exact Eventually.of_forall hasDerivAt_id
  · exact hasDerivAt_const x 1

theorem input_bounds_sound (a : Bounds) (x : ℝ) (h : a.encloses x) :
    (inputBounds a).encloses (inputExact x) := ⟨h,by exact_mod_cast point_sound 1,by exact_mod_cast point_sound 0⟩

/-- The nonnegative lower bound for a square avoids spurious zero-crossing
    in denominators such as 1+x^2. -/
def squareBounds (a : Bounds) : Bounds :=
  ⟨if 0 ≤ a.lo then a.lo^2 else if a.hi ≤ 0 then a.hi^2 else 0,
    max (a.lo^2) (a.hi^2)⟩

theorem square_bounds_sound (a : Bounds) (x : ℝ) (h : a.encloses x) : (squareBounds a).encloses (x^2) := by
  have hl := h.1; have hh := h.2
  unfold squareBounds Bounds.encloses
  dsimp
  constructor
  · split
    next hp =>
      have hp' : 0 ≤ (a.lo:ℝ) := by exact_mod_cast hp
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ x+a.lo by linarith)]
    next _ =>
      split
      next hn =>
        have hn' : (a.hi:ℝ) ≤ 0 := by exact_mod_cast hn
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ -(x+a.hi) by linarith)]
      next _ => positivity
  · push_cast
    by_cases hx : 0 ≤ x
    · apply le_max_of_le_right
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ x+a.hi by linarith)]
    · apply le_max_of_le_left
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ -(x+a.lo) by linarith)]

noncomputable def squareExact (a : ScalarJet ℝ) : ScalarJet ℝ :=
  ⟨a.value^2,2*a.value*a.first,2*(a.first^2+a.value*a.second)⟩
def squareJetBounds (a : ScalarJet Bounds) : ScalarJet Bounds :=
  ⟨squareBounds a.value,scale (product a.value a.first) 2,
    scale (add (squareBounds a.first) (product a.value a.second)) 2⟩

theorem square_jet {f : ℝ → ℝ} {x : ℝ} {a : ScalarJet ℝ} (h : IsJet f x a) :
    IsJet (fun t => f t^2) x (squareExact a) := by
  have he : squareExact a = mulExact a a := by
    cases a; simp [squareExact,mulExact]; ring_nf; simp
  rw [he]
  simpa only [pow_two] using mul_jet h h

theorem square_jet_bounds_sound {a : ScalarJet Bounds} {u : ScalarJet ℝ} (h : a.encloses u) :
    (squareJetBounds a).encloses (squareExact u) := by
  refine ⟨square_bounds_sound _ _ h.1,?_,?_⟩
  · have hh := scale_sound _ 2 _ (product_sound _ _ _ _ h.1 h.2.1)
    simpa [squareJetBounds,squareExact,mul_assoc] using hh
  · simpa [squareJetBounds,squareExact] using scale_sound _ 2 _
      (add_sound _ _ _ _ (square_bounds_sound _ _ h.2.1) (product_sound _ _ _ _ h.1 h.2.2))

/-- Local elementary jets are derivatives of the named real functions. -/
noncomputable def expExact (x : ℝ) : ScalarJet ℝ := ⟨Real.exp x,Real.exp x,Real.exp x⟩
def expJet (a : Bounds) (n : ℕ) : Option (ScalarJet Bounds) := do
  let e ← expInterval a n
  pure ⟨e,e,e⟩

theorem exp_jet (x : ℝ) : IsJet Real.exp x (expExact x) :=
  jet_of_field _ _ _ _ (Eventually.of_forall Real.hasDerivAt_exp) (Real.hasDerivAt_exp x)

theorem exp_jet_sound (a : Bounds) (x : ℝ) (n : ℕ) (b : ScalarJet Bounds)
    (ha : a.encloses x) (h : expJet a n = some b) : b.encloses (expExact x) := by
  unfold expJet at h
  rcases Option.bind_eq_some_iff.mp h with ⟨e,he,h⟩
  simp only [Option.pure_def,Option.some.injEq] at h
  subst b
  have hh := exp_interval_sound _ _ _ n ha he
  exact ⟨hh,hh,hh⟩

noncomputable def reciprocalExact (x : ℝ) : ScalarJet ℝ := ⟨x⁻¹,-1/x^2,2/x^3⟩
def reciprocalJet (a : Bounds) : Option (ScalarJet Bounds) := do
  let i ← reciprocal a
  let s := squareBounds i
  pure ⟨i,neg s,scale (product s i) 2⟩

theorem reciprocal_jet (x : ℝ) (hx : x ≠ 0) : IsJet (fun t => t⁻¹) x (reciprocalExact x) := by
  apply jet_of_field (d := fun t => -1/t^2)
  · filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    simpa [neg_div,one_div] using (hasDerivAt_inv ht)
  · have h := (((hasDerivAt_id x).pow 2).inv (pow_ne_zero _ hx)).neg
    convert h using 1
    · funext t; simp [one_div,neg_div]
    · simp [id_eq]; field_simp [hx]

theorem reciprocal_jet_sound (a : Bounds) (x : ℝ) (b : ScalarJet Bounds) (ha : a.encloses x)
    (h : reciprocalJet a = some b) : x ≠ 0 ∧ b.encloses (reciprocalExact x) := by
  unfold reciprocalJet at h
  rcases Option.bind_eq_some_iff.mp h with ⟨i,hi,h⟩
  simp only [Option.pure_def,Option.some.injEq] at h
  subst b
  obtain ⟨hx,he⟩ := reciprocal_sound _ _ _ ha hi
  rw [one_div] at he
  have hs := square_bounds_sound _ _ he
  refine ⟨hx,he,?_,?_⟩
  · convert neg_sound _ _ hs using 1
    simp [reciprocalExact,one_div,inv_pow,neg_div]
  · convert scale_sound _ 2 _ (product_sound _ _ _ _ hs he) using 1
    simp [reciprocalExact]; field_simp [hx]

noncomputable def logExact (x : ℝ) : ScalarJet ℝ := ⟨Real.log x,1/x,-1/x^2⟩
def logJet (a : Bounds) (n : ℕ) : Option (ScalarJet Bounds) := do
  if a.lo ≤ 0 then none else
    let v ← logInterval a n
    let i ← reciprocal a
    pure ⟨v,i,neg (squareBounds i)⟩

theorem log_jet (x : ℝ) (hx : 0 < x) : IsJet Real.log x (logExact x) := by
  apply jet_of_field (d := fun t => 1/t)
  · filter_upwards [Ioi_mem_nhds hx] with t ht
    simpa [one_div] using Real.hasDerivAt_log ht.ne'
  · simpa [neg_div,one_div] using hasDerivAt_inv hx.ne'

theorem log_jet_sound (a : Bounds) (x : ℝ) (n : ℕ) (b : ScalarJet Bounds) (ha : a.encloses x)
    (h : logJet a n = some b) : 0 < x ∧ b.encloses (logExact x) := by
  unfold logJet at h
  split at h
  next _ => contradiction
  next hp =>
    rcases Option.bind_eq_some_iff.mp h with ⟨v,hv,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨i,hi,h⟩
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    obtain ⟨_,he⟩ := reciprocal_sound _ _ _ ha hi
    refine ⟨(show (0:ℝ) < a.lo by exact_mod_cast lt_of_not_ge hp).trans_le ha.1,log_interval_sound _ _ _ _ ha hv,he,?_⟩
    convert neg_sound _ _ (square_bounds_sound _ _ he) using 1
    simp [logExact,one_div,inv_pow,neg_div]

/-- A monotonic interval square root, using the earlier total rational
    bisection. The derivative certificate needs a strictly positive input. -/
def sqrtInterval (a : Bounds) (steps : ℕ) : Option Bounds := do
  let lo ← sqrtAuto a.lo steps
  let hi ← sqrtAuto a.hi steps
  pure ⟨lo.lo,hi.hi⟩

theorem sqrt_interval_sound (a : Bounds) (x : ℝ) (steps : ℕ) (b : Bounds) (ha : a.encloses x)
    (h : sqrtInterval a steps = some b) : 0 ≤ x ∧ b.encloses (Real.sqrt x) := by
  unfold sqrtInterval at h
  rcases Option.bind_eq_some_iff.mp h with ⟨l,hl,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨u,hu,h⟩
  simp only [Option.pure_def,Option.some.injEq] at h
  subst b
  obtain ⟨hp,he,_⟩ := sqrt_auto_sound _ _ _ hl
  obtain ⟨_,hf,_⟩ := sqrt_auto_sound _ _ _ hu
  exact ⟨(show (0:ℝ) ≤ a.lo by exact_mod_cast hp).trans ha.1,
    he.1.trans (Real.sqrt_le_sqrt ha.1),(Real.sqrt_le_sqrt ha.2).trans hf.2⟩

noncomputable def sqrtExact (x : ℝ) : ScalarJet ℝ :=
  ⟨Real.sqrt x,1/(2*Real.sqrt x),-1/(4*(Real.sqrt x)^3)⟩
def sqrtJet (a : Bounds) (steps : ℕ) : Option (ScalarJet Bounds) :=
  if 0 < a.lo then do
    let v ← sqrtInterval a steps
    let i ← reciprocal v
    pure ⟨v,scale i (1/2),scale (product (squareBounds i) i) (-1/4)⟩
  else none

theorem sqrt_jet (x : ℝ) (hx : 0 < x) : IsJet Real.sqrt x (sqrtExact x) := by
  apply jet_of_field (d := fun t => 1/(2*Real.sqrt t))
  · filter_upwards [Ioi_mem_nhds hx] with t ht
    exact Real.hasDerivAt_sqrt ht.ne'
  · have h := ((InverseFunctionDerivatives.inv_sqrt_derivative id 1 x (hasDerivAt_id x) hx).const_mul (1/2:ℝ))
    convert h using 1
    · funext t; simp only [id_eq]; ring
    · simp only [id_eq]; ring

theorem sqrt_jet_sound (a : Bounds) (x : ℝ) (steps : ℕ) (b : ScalarJet Bounds) (ha : a.encloses x)
    (h : sqrtJet a steps = some b) : 0 < x ∧ b.encloses (sqrtExact x) := by
  unfold sqrtJet at h
  split at h
  next hp =>
    rcases Option.bind_eq_some_iff.mp h with ⟨v,hv,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨i,hi,h⟩
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    have hx : 0 < x := (show (0:ℝ) < a.lo by exact_mod_cast hp).trans_le ha.1
    obtain ⟨_,he⟩ := sqrt_interval_sound _ _ _ _ ha hv
    obtain ⟨_,hf⟩ := reciprocal_sound _ _ _ he hi
    refine ⟨hx,he,?_,?_⟩
    · convert scale_sound _ (1/2) _ hf using 1
      simp [sqrtExact]; ring
    · convert scale_sound _ (-1/4) _ (product_sound _ _ _ _ (square_bounds_sound _ _ hf) hf) using 1
      simp [sqrtExact]; ring
  next _ => contradiction

/-- For trigonometric functions at an uncertain input, evaluate the midpoint
    and enlarge by its radius using the global 1-Lipschitz bound. -/
def midpoint (a : Bounds) : ℚ := (a.lo+a.hi)/2
def radius (a : Bounds) : ℚ := (a.hi-a.lo)/2

theorem midpoint_radius (a : Bounds) (x : ℝ) (h : a.encloses x) : |x-(midpoint a:ℝ)| ≤ (radius a:ℝ) := by
  unfold midpoint radius
  push_cast
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

def sincosInterval (a : Bounds) (p n : ℕ) : Option (Bounds × Bounds) := do
  let (s,c) ← sincosFull (midpoint a) p n
  pure (widen s (radius a),widen c (radius a))

theorem sincos_interval_sound (a : Bounds) (x : ℝ) (p n : ℕ) (s c : Bounds) (ha : a.encloses x)
    (h : sincosInterval a p n = some (s,c)) : s.encloses (Real.sin x) ∧ c.encloses (Real.cos x) := by
  unfold sincosInterval at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨u,v⟩,hv,h⟩
  simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  rcases h with ⟨hs,hc⟩
  subst s; subst c
  obtain ⟨hu,hv'⟩ := sincos_full_sound _ _ _ _ _ hv
  exact ⟨widen_sound _ _ _ _ hu ((Real.abs_sin_sub_sin_le _ _).trans (midpoint_radius _ _ ha)),
    widen_sound _ _ _ _ hv' ((Real.abs_cos_sub_cos_le _ _).trans (midpoint_radius _ _ ha))⟩

noncomputable def sinExact (x : ℝ) : ScalarJet ℝ := ⟨Real.sin x,Real.cos x,-Real.sin x⟩
noncomputable def cosExact (x : ℝ) : ScalarJet ℝ := ⟨Real.cos x,-Real.sin x,-Real.cos x⟩

def sinJet (a : Bounds) (p n : ℕ) : Option (ScalarJet Bounds) := do
  let (s,c) ← sincosInterval a p n
  pure ⟨s,c,neg s⟩

def cosJet (a : Bounds) (p n : ℕ) : Option (ScalarJet Bounds) := do
  let (s,c) ← sincosInterval a p n
  pure ⟨c,neg s,neg c⟩

theorem sin_jet (x : ℝ) : IsJet Real.sin x (sinExact x) :=
  jet_of_field _ _ _ _ (Eventually.of_forall Real.hasDerivAt_sin) (Real.hasDerivAt_cos x)

theorem cos_jet (x : ℝ) : IsJet Real.cos x (cosExact x) :=
  jet_of_field _ _ _ _ (Eventually.of_forall Real.hasDerivAt_cos) (Real.hasDerivAt_sin x).neg

theorem sin_jet_sound (a : Bounds) (x : ℝ) (p n : ℕ) (b : ScalarJet Bounds)
    (ha : a.encloses x) (h : sinJet a p n = some b) : b.encloses (sinExact x) := by
  unfold sinJet at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨s,c⟩,hs,h⟩
  simp only [Option.pure_def,Option.some.injEq] at h
  subst b
  obtain ⟨he,hc⟩ := sincos_interval_sound _ _ _ _ _ _ ha hs
  exact ⟨he,hc,neg_sound _ _ he⟩

theorem cos_jet_sound (a : Bounds) (x : ℝ) (p n : ℕ) (b : ScalarJet Bounds)
    (ha : a.encloses x) (h : cosJet a p n = some b) : b.encloses (cosExact x) := by
  unfold cosJet at h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨s,c⟩,hs,h⟩
  simp only [Option.pure_def,Option.some.injEq] at h
  subst b
  obtain ⟨he,hc⟩ := sincos_interval_sound _ _ _ _ _ _ ha hs
  exact ⟨hc,neg_sound _ _ he,neg_sound _ _ hc⟩

noncomputable def atanExact (x : ℝ) : ScalarJet ℝ :=
  ⟨Real.arctan x,1/(1+x^2),-2*x/(1+x^2)^2⟩

def atanJet (a : Bounds) (n p : ℕ) : Option (ScalarJet Bounds) := do
  let v ← atanInterval a n p
  let i ← reciprocal (shift (squareBounds a) 1)
  pure ⟨v,i,scale (product a (squareBounds i)) (-2)⟩

theorem atan_jet (x : ℝ) : IsJet Real.arctan x (atanExact x) :=
  ⟨rfl,InverseFunctionDerivatives.atan_derivative x,InverseFunctionDerivatives.atan_second_derivative x,
    Eventually.of_forall fun t => (InverseFunctionDerivatives.atan_derivative t).differentiableAt⟩

theorem atan_jet_sound (a : Bounds) (x : ℝ) (n p : ℕ) (b : ScalarJet Bounds)
    (ha : a.encloses x) (h : atanJet a n p = some b) : b.encloses (atanExact x) := by
  unfold atanJet at h
  rcases Option.bind_eq_some_iff.mp h with ⟨v,hv,h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨i,hi,h⟩
  simp only [Option.pure_def,Option.some.injEq] at h
  subst b
  have hd : (shift (squareBounds a) 1).encloses (1+x^2) := by
    simpa [add_comm] using shift_sound _ 1 _ (square_bounds_sound _ _ ha)
  obtain ⟨_,he⟩ := reciprocal_sound _ _ _ hd hi
  refine ⟨atan_interval_sound _ _ _ _ _ ha hv,he,?_⟩
  convert scale_sound _ (-2) _ (product_sound _ _ _ _ ha (square_bounds_sound _ _ he)) using 1
  simp [atanExact]; ring

end AxiomADResearch.ScalarJetPrimitives
