module
public import NativeUnaryAdmission

@[expose] public section

namespace AxiomADResearch.NativeIntervalUnary
open RationalQuadrature RationalLogBounds NativeUnaryReference ScalarJetReference
set_option maxHeartbeats 1000000

/-- Independent interval specification for the seven native unary operations.
    Unlike pointwise checking, this accepts uncertainty in upstream results.
    Exponential work is guarded to bound the rational powering scale; exact
    polynomial/reciprocal operations and range-reduced logarithm have no
    arbitrary input-magnitude limit. The precision budget is a resource guard. -/
def expGuard (a : Interval) : Bool := decide (|a.lo| ≤ 64 ∧ |a.hi| ≤ 64)

def logisticBoxes (a : Interval) (n : ℕ) : Interval × Interval :=
  let e := expInterval a n
  let r := positiveInv (plus (point 1) e)
  (product e r,r)

theorem exp_interval_nonneg (a : Interval) (n : ℕ) : 0 ≤ (expInterval a n).lo := by
  unfold expInterval expPoint
  dsimp only
  apply pow_nonneg
  unfold smallExp
  exact le_max_left _ _

theorem logistic_boxes_sound (a : Interval) (x : ℝ) (n : ℕ) (h : Encloses a x) :
    Encloses (logisticBoxes a n).1 (logistic x) ∧ Encloses (logisticBoxes a n).2 (1-logistic x) := by
  have he := exp_interval_sound a n x h
  have hd : 0 < (plus (point 1) (expInterval a n)).lo := by
    change 0 < 1+(expInterval a n).lo
    linarith [exp_interval_nonneg a n]
  have hr := positive_inv_sound _ _ (plus_sound _ _ _ _ (point_sound 1) he) hd
  have hp := product_sound _ _ _ _ he hr
  have heq : 1-logistic x = 1/(1+Real.exp x) := by
    unfold logistic
    field_simp [show 1+Real.exp x ≠ 0 by positivity]
    ring
  refine ⟨?_,?_⟩
  · simpa only [logisticBoxes,logistic,div_eq_mul_inv,one_mul,Rat.cast_one] using hp
  · rw [heq]
    simpa only [logisticBoxes,Rat.cast_one] using hr

def referenceInterval (o : Op) (a : Interval) (n : ℕ) : Option (ScalarJet Interval) :=
  if n > 64 then none else
  match o with
  | .neg => some ⟨neg a,point (-1),point 0⟩
  | .square => some ⟨square a,scale 2 a,point 2⟩
  | .exp => if expGuard a then let e := expInterval a n; some ⟨e,e,e⟩ else none
  | .log => do
    let v ← logInterval a n
    let r ← signedInv a
    pure ⟨v,r,neg (square r)⟩
  | .inv => do
    let r ← signedInv a
    pure ⟨r,neg (square r),scale 2 (product (square r) r)⟩
  | .softplus => if expGuard a then do
    let v ← logInterval (plus (point 1) (expInterval a n)) n
    let (p,q) := logisticBoxes a n
    pure ⟨v,p,product p q⟩
    else none
  | .sigmoid => if expGuard a then
    let (p,q) := logisticBoxes a n
    let d := product p q
    some ⟨p,d,product d (plus q (neg p))⟩
    else none

theorem reference_interval_sound (o : Op) (a : Interval) (x : ℝ) (n : ℕ) (j : ScalarJet Interval)
    (ha : Encloses a x) (h : referenceInterval o a n = some j) :
    valid o x ∧ j.encloses ⟨denote o x,slope o x,curvature o x⟩ := by
  have hn : ¬ n > 64 := by
    intro hn
    simp [referenceInterval,hn] at h
  cases o with
  | neg =>
    simp only [referenceInterval,hn,ite_false,Option.some.injEq] at h
    subst j
    refine ⟨trivial,neg_sound _ _ ha,?_,?_⟩
    · simpa only [NativeUnaryReference.slope,Rat.cast_neg,Rat.cast_one] using point_sound (-1)
    · simpa only [curvature,Rat.cast_zero] using point_sound 0
  | square =>
    simp only [referenceInterval,hn,ite_false,Option.some.injEq] at h
    subst j
    refine ⟨trivial,square_sound _ _ ha,?_,?_⟩
    · simpa only [NativeUnaryReference.slope,Rat.cast_ofNat] using scale_sound 2 _ _ ha
    · simpa only [curvature,Rat.cast_ofNat] using point_sound 2
  | exp =>
    simp only [referenceInterval,hn,ite_false] at h
    split at h
    next _ =>
      cases h
      exact ⟨trivial,exp_interval_sound _ _ _ ha,exp_interval_sound _ _ _ ha,exp_interval_sound _ _ _ ha⟩
    next _ => contradiction
  | log =>
    simp only [referenceInterval,hn,ite_false] at h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have he := log_interval_sound _ _ _ _ ha hv
    have hi := signed_inv_sound _ _ _ ha hr
    exact ⟨he.1,he.2,hi.2,neg_sound _ _ (square_sound _ _ hi.2)⟩
  | inv =>
    simp only [referenceInterval,hn,ite_false] at h
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have he := signed_inv_sound _ _ _ ha hr
    refine ⟨he.1,he.2,neg_sound _ _ (square_sound _ _ he.2),?_⟩
    have hc := scale_sound 2 _ _ (product_sound _ _ _ _ (square_sound _ _ he.2) he.2)
    convert hc using 1
    unfold curvature
    push_cast
    ring
  | softplus =>
    simp only [referenceInterval,hn,ite_false] at h
    split at h
    next _ =>
      obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      have he := log_interval_sound _ _ _ _ (plus_sound _ _ _ _ (point_sound 1) (exp_interval_sound _ _ _ ha)) hv
      have hp := logistic_boxes_sound a x n ha
      refine ⟨trivial,?_,hp.1,product_sound _ _ _ _ hp.1 hp.2⟩
      simpa only [denote,softplus,Rat.cast_one] using he.2
    next _ => contradiction
  | sigmoid =>
    simp only [referenceInterval,hn,ite_false] at h
    split at h
    next _ =>
      cases h
      have hp := logistic_boxes_sound a x n ha
      have hd := product_sound _ _ _ _ hp.1 hp.2
      refine ⟨trivial,hp.1,hd,?_⟩
      simpa only [curvature,sub_eq_add_neg] using
        product_sound _ _ _ _ hd (plus_sound _ _ _ _ hp.2 (neg_sound _ _ hp.1))
    next _ => contradiction

open NativeUnaryAdmission

/-- Exact-point native admission with the operation-specific guard, rather
    than the older global |x| <= 64 cap. This still does not assert that every
    native execution will be admitted. -/
def checkCallWide (o : Op) (c : Call Nat) (r : Result4 Nat) (n : ℕ) (atol rtol : ℚ) : Bool :=
  match decodeCall c,decodeResult r with
  | some a,some v =>
    match referenceInterval o (point a.x) n with
    | some j => within4 (contract j a) v atol rtol
    | none => false
  | _,_ => false

theorem check_call_wide_sound (o : Op) (c : Call Nat) (r : Result4 Nat) (n : ℕ) (atol rtol : ℚ)
    (h : checkCallWide o c r n atol rtol = true) :
    ∃ a out, decodeCall c = some a ∧ decodeResult r = some out ∧ valid o a.x ∧ Error4 out (target o a) atol rtol := by
  unfold checkCallWide at h
  split at h
  next a out ha hr =>
    split at h
    next j hj =>
      obtain ⟨hv,hb⟩ := reference_interval_sound o (point a.x) a.x n j (point_sound _) hj
      have jet := unary_jet o a.x hv
      have hc : Contains4 (contract j a) (target o a) := by
        unfold Contains4 contract target
        dsimp only
        rw [jet.first_deriv.deriv,jet.second_deriv.deriv]
        refine ⟨hb.1,scale_sound _ _ _ hb.2.1,scale_sound _ _ _ hb.2.1,?_⟩
        have he := plus_sound _ _ _ _ (scale_sound a.dseed _ _ hb.2.1) (scale_sound (a.seed*a.dx) _ _ hb.2.2)
        simpa only [Rat.cast_mul] using he
      exact ⟨a,out,ha,hr,hv,within4_sound _ _ _ _ _ hc h⟩
    next _ => contradiction
  next _ => contradiction

def checkGradientWide (o : Op) (x y g n : Nat) (atol rtol : ℚ) : Bool :=
  match decodeWord x,decodeWord y,decodeWord g with
  | some a,some v,some d =>
    match referenceInterval o (point a) n with
    | some b => within b.value v atol rtol && within b.first d atol rtol
    | none => false
  | _,_,_ => false

theorem check_gradient_wide_sound (o : Op) (x y g n : Nat) (atol rtol : ℚ)
    (h : checkGradientWide o x y g n atol rtol = true) :
    ∃ a v d, decodeWord x = some a ∧ decodeWord y = some v ∧ decodeWord g = some d ∧ valid o a ∧
      |(v:ℝ)-denote o a| ≤ (atol:ℝ)+(rtol:ℝ)*|denote o a| ∧
      |(d:ℝ)-deriv (denote o) a| ≤ (atol:ℝ)+(rtol:ℝ)*|deriv (denote o) a| := by
  unfold checkGradientWide at h
  split at h
  next a v d ha hv hd =>
    split at h
    next b hb =>
      obtain ⟨hg,he⟩ := reference_interval_sound o (point a) a n b (point_sound a) hb
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨a,v,d,ha,hv,hd,hg,within_sound _ _ _ _ _ he.1 h1,?_⟩
      rw [(unary_jet o a hg).first_deriv.deriv]
      exact within_sound _ _ _ _ _ he.2.1 h2
    next _ => contradiction
  next _ => contradiction

end AxiomADResearch.NativeIntervalUnary
