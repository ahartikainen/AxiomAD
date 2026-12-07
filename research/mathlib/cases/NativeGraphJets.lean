module
public import NativeIntervalUnary

@[expose] public section

namespace AxiomADResearch.NativeGraphJets
open RationalQuadrature NativeUnaryReference NativeIntervalUnary NativeUnaryAdmission
set_option maxHeartbeats 1500000

/-- Independent scalar expression language for translation validation. Finite
    indices are checked by the type, and repeated references are not deduplicated. -/
inductive Expr (n : Nat) where
  | var : Fin n → Expr n
  | const : ℚ → Expr n
  | unary : Op → Expr n → Expr n
  | add : Expr n → Expr n → Expr n
  | mul : Expr n → Expr n → Expr n

noncomputable def value (x : Fin n → ℝ) : Expr n → ℝ
  | .var i => x i
  | .const c => c
  | .unary o a => denote o (value x a)
  | .add a b => value x a + value x b
  | .mul a b => value x a * value x b

noncomputable def tangent (x dx : Fin n → ℝ) : Expr n → ℝ
  | .var i => dx i
  | .const _ => 0
  | .unary o a => NativeUnaryReference.slope o (value x a) * tangent x dx a
  | .add a b => tangent x dx a + tangent x dx b
  | .mul a b => tangent x dx a * value x b + value x a * tangent x dx b

noncomputable def mixed (x dx u du : Fin n → ℝ) : Expr n → ℝ
  | .var i => du i
  | .const _ => 0
  | .unary o a => curvature o (value x a) * tangent x dx a * tangent x u a +
      NativeUnaryReference.slope o (value x a) * mixed x dx u du a
  | .add a b => mixed x dx u du a + mixed x dx u du b
  | .mul a b => mixed x dx u du a * value x b + tangent x u a * tangent x dx b +
      tangent x dx a * tangent x u b + value x a * mixed x dx u du b

def Valid (x : Fin n → ℝ) : Expr n → Prop
  | .var _ | .const _ => True
  | .unary o a => Valid x a ∧ valid o (value x a)
  | .add a b | .mul a b => Valid x a ∧ Valid x b

theorem tangent_correct (e : Expr n) (x : Fin n → ℝ → ℝ) (dx : Fin n → ℝ) (t : ℝ)
    (hx : ∀ i, HasDerivAt (x i) (dx i) t) (hv : Valid (fun i => x i t) e) :
    HasDerivAt (fun s => value (fun i => x i s) e) (tangent (fun i => x i t) dx e) t := by
  induction e with
  | var i => exact hx i
  | const c => exact hasDerivAt_const t (c:ℝ)
  | unary o a ih => exact (first_sound o _ hv.2).comp t (ih hv.1)
  | add a b ia ib => exact (ia hv.1).add (ib hv.2)
  | mul a b ia ib => exact (ia hv.1).mul (ib hv.2)

/-- Differentiating the first directional derivative, including changing probe
    directions. With a coordinate probe this is a Hessian-vector coordinate. -/
theorem mixed_correct (e : Expr n) (x u : Fin n → ℝ → ℝ) (dx du : Fin n → ℝ) (t : ℝ)
    (hx : ∀ i, HasDerivAt (x i) (dx i) t) (hu : ∀ i, HasDerivAt (u i) (du i) t)
    (hv : Valid (fun i => x i t) e) :
    HasDerivAt (fun s => tangent (fun i => x i s) (fun i => u i s) e)
      (mixed (fun i => x i t) dx (fun i => u i t) du e) t := by
  induction e with
  | var i => exact hu i
  | const c => exact hasDerivAt_const t 0
  | unary o a ih =>
    have h := ((slope_sound o _ hv.2).comp t (tangent_correct a x dx t hx hv.1)).mul (ih hv.1)
    exact h
  | add a b ia ib => exact (ia hv.1).add (ib hv.2)
  | mul a b ia ib =>
    have h := ((ia hv.1).mul (tangent_correct b x dx t hx hv.2)).add
      ((tangent_correct a x dx t hx hv.1).mul (ib hv.2))
    convert h using 1
    · funext s; rfl
    · simp only [mixed]; ring

/-- A two-direction jet, evaluated by forward propagation, independent of the
    native reverse sweep. The second direction may change with the first. -/
def eval (x : Fin n → Result4 Interval) (p : Nat) : Expr n → Option (Result4 Interval)
  | .var i => some (x i)
  | .const c => some ⟨point c,point 0,point 0,point 0⟩
  | .unary o a => do
    let z ← eval x p a
    let j ← referenceInterval o z.value p
    pure ⟨j.value,product j.first z.jvp,product j.first z.gradient,
      plus (product (product j.second z.jvp) z.gradient) (product j.first z.hvp)⟩
  | .add a b => do
    let r ← eval x p a
    let s ← eval x p b
    pure ⟨plus r.value s.value,plus r.jvp s.jvp,plus r.gradient s.gradient,plus r.hvp s.hvp⟩
  | .mul a b => do
    let r ← eval x p a
    let s ← eval x p b
    pure ⟨product r.value s.value,
      plus (product r.jvp s.value) (product r.value s.jvp),
      plus (product r.gradient s.value) (product r.value s.gradient),
      plus (plus (plus (product r.hvp s.value) (product r.gradient s.jvp))
        (product r.jvp s.gradient)) (product r.value s.hvp)⟩

noncomputable def exactJet (x dx u du : Fin n → ℝ) (e : Expr n) : Result4 ℝ :=
  ⟨value x e,tangent x dx e,tangent x u e,mixed x dx u du e⟩

theorem eval_sound (e : Expr n) (b : Fin n → Result4 Interval) (x dx u du : Fin n → ℝ)
    (p : Nat) (out : Result4 Interval)
    (hb : ∀ i, Contains4 (b i) ⟨x i,dx i,u i,du i⟩) (h : eval b p e = some out) :
    Valid x e ∧ Contains4 out (exactJet x dx u du e) := by
  induction e generalizing out with
  | var i =>
    change some (b i) = some out at h
    cases h
    exact ⟨trivial,hb i⟩
  | const c =>
    change some ⟨point c,point 0,point 0,point 0⟩ = some out at h
    cases h
    refine ⟨trivial,point_sound c,?_,?_,?_⟩ <;> simpa only [exactJet,tangent,mixed,Rat.cast_zero] using point_sound 0
  | unary o a ih =>
    simp only [eval] at h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨j,hj,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨hv,he⟩ := ih z hz
    obtain ⟨ho,hs⟩ := reference_interval_sound o z.value (value x a) p j he.1 hj
    exact ⟨⟨hv,ho⟩,hs.1,product_sound _ _ _ _ hs.2.1 he.2.1,
      product_sound _ _ _ _ hs.2.1 he.2.2.1,
      plus_sound _ _ _ _ (product_sound _ _ _ _ (product_sound _ _ _ _ hs.2.2 he.2.1) he.2.2.1)
        (product_sound _ _ _ _ hs.2.1 he.2.2.2)⟩
  | add a b ia ib =>
    simp only [eval] at h
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨va,ra⟩ := ia r hr
    obtain ⟨vb,rb⟩ := ib s hs
    exact ⟨⟨va,vb⟩,plus_sound _ _ _ _ ra.1 rb.1,plus_sound _ _ _ _ ra.2.1 rb.2.1,
      plus_sound _ _ _ _ ra.2.2.1 rb.2.2.1,plus_sound _ _ _ _ ra.2.2.2 rb.2.2.2⟩
  | mul a b ia ib =>
    simp only [eval] at h
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨va,ra⟩ := ia r hr
    obtain ⟨vb,rb⟩ := ib s hs
    exact ⟨⟨va,vb⟩,product_sound _ _ _ _ ra.1 rb.1,
      plus_sound _ _ _ _ (product_sound _ _ _ _ ra.2.1 rb.1) (product_sound _ _ _ _ ra.1 rb.2.1),
      plus_sound _ _ _ _ (product_sound _ _ _ _ ra.2.2.1 rb.1) (product_sound _ _ _ _ ra.1 rb.2.2.1),
      plus_sound _ _ _ _ (plus_sound _ _ _ _ (plus_sound _ _ _ _ (product_sound _ _ _ _ ra.2.2.2 rb.1)
        (product_sound _ _ _ _ ra.2.2.1 rb.2.1)) (product_sound _ _ _ _ ra.2.1 rb.2.2.1))
        (product_sound _ _ _ _ ra.1 rb.2.2.2)⟩

def boxes (x dx u du : Fin n → ℚ) (i : Fin n) : Result4 Interval :=
  ⟨point (x i),point (dx i),point (u i),point (du i)⟩

def check (e : Expr n) (x dx u du : Fin n → ℚ) (p : Nat) (r : Result4 Nat) (atol rtol : ℚ) : Bool :=
  match eval (boxes x dx u du) p e, decodeResult r with
  | some b,some v => within4 b v atol rtol
  | _,_ => false

theorem check_sound (e : Expr n) (x dx u du : Fin n → ℚ) (p : Nat) (r : Result4 Nat) (atol rtol : ℚ)
    (h : check e x dx u du p r atol rtol = true) :
    ∃ out, decodeResult r = some out ∧ Valid (fun i => (x i:ℝ)) e ∧
      Error4 out (exactJet (fun i => (x i:ℝ)) (fun i => (dx i:ℝ)) (fun i => (u i:ℝ)) (fun i => (du i:ℝ)) e) atol rtol := by
  unfold check at h
  split at h
  next b v hb hd =>
    obtain ⟨hv,he⟩ := eval_sound e (boxes x dx u du) (fun i => (x i:ℝ)) (fun i => (dx i:ℝ))
      (fun i => (u i:ℝ)) (fun i => (du i:ℝ)) p b
      (fun i => ⟨point_sound _,point_sound _,point_sound _,point_sound _⟩) hb
    exact ⟨v,hd,hv,within4_sound _ _ _ _ _ he h⟩
  next _ => contradiction

end AxiomADResearch.NativeGraphJets
