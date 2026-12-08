import BulkGlmContracts

namespace AxiomADResearch.BulkOptimizationContracts
open BulkGlmContracts StableBoundedTransform

/-! Signed-margin Bernoulli algebra. The mathematical exp/log provider is
exact here; the native libm and multiply/divide rounding budgets remain open. -/
noncomputable def labelSign (y : Bool) : ℝ := if y then 1 else -1
noncomputable def margin (y : Bool) (z : ℝ) : ℝ := labelSign y * z
noncomputable def q (z : ℝ) : ℝ := Real.exp (-|z|)
noncomputable def inv (z : ℝ) : ℝ := 1 / (1 + q z)
noncomputable def marginValue (y : Bool) (z : ℝ) : ℝ :=
  let m := margin y z
  if 0 ≤ m then -Real.log (1 + q m) else m - Real.log (1 + q m)
noncomputable def marginScore (y : Bool) (z : ℝ) : ℝ :=
  let m := margin y z
  labelSign y * (if 0 ≤ m then q m * inv m else inv m)
noncomputable def marginCurvature (y : Bool) (z : ℝ) : ℝ :=
  -(q (margin y z) * inv (margin y z)) * inv (margin y z)

theorem signed_margin_abs (y : Bool) (z : ℝ) : |margin y z| = |z| := by
  cases y <;> simp [margin,labelSign]

theorem q_positive (z : ℝ) : 0 < q z := Real.exp_pos _

theorem q_le_one (z : ℝ) : q z ≤ 1 := by
  unfold q
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (abs_nonneg z))

theorem inv_positive (z : ℝ) : 0 < inv z := by
  unfold inv q
  positivity

theorem margin_value (y : Bool) (z : ℝ) :
    marginValue y z = bern (if y then 1 else 0) z := by
  rw [bern_stable_value]
  rcases lt_trichotomy z 0 with h | h | h
  · cases y <;> simp [marginValue,margin,labelSign,q,abs_of_neg h,
      abs_of_pos (neg_pos.mpr h), not_le.mpr h, neg_nonneg.mpr h.le]
  · subst z
    cases y <;> simp [marginValue,margin,labelSign,q]
  · cases y <;> simp [marginValue,margin,labelSign,q,abs_of_pos h,
      abs_of_neg (neg_neg_of_pos h),h.le,not_le.mpr (neg_neg_of_pos h)]

theorem margin_score (y : Bool) (z : ℝ) :
    marginScore y z = bernScore (if y then 1 else 0) z := by
  rw [bern_stable_score]
  rcases lt_trichotomy z 0 with h | h | h
  · cases y <;> simp [marginScore,margin,labelSign,q,inv,abs_of_neg h,
      abs_of_pos (neg_pos.mpr h),not_le.mpr h,neg_nonneg.mpr h.le,div_eq_mul_inv]
  · subst z
    cases y <;> simp [marginScore,margin,labelSign,q,inv,div_eq_mul_inv]
  · cases y <;> simp [marginScore,margin,labelSign,q,inv,abs_of_pos h,
      abs_of_neg (neg_neg_of_pos h),h.le,not_le.mpr (neg_neg_of_pos h),div_eq_mul_inv]

theorem margin_curvature (y : Bool) (z : ℝ) :
    marginCurvature y z = -(sigmoid z * complement z) := by
  unfold marginCurvature inv
  rw [show q (margin y z) = q z by simp [q,signed_margin_abs],bern_curvature]
  by_cases h : 0 ≤ z
  · simp [q,abs_of_nonneg h,h,div_eq_mul_inv,pow_two, mul_assoc]
  · simp [q,abs_of_neg (lt_of_not_ge h),h,div_eq_mul_inv,pow_two,mul_assoc]

theorem signed_margin_deriv (y : Bool) (z : ℝ) :
    HasDerivAt (marginValue y) (marginScore y z) z := by
  rw [margin_score,show marginValue y = bern (if y then 1 else 0) by
    funext x; exact margin_value y x]
  exact bern_deriv _ _

theorem signed_margin_score_deriv (y : Bool) (z : ℝ) :
    HasDerivAt (marginScore y) (marginCurvature y z) z := by
  rw [margin_curvature,show marginScore y = bernScore (if y then 1 else 0) by
    funext x; exact margin_score y x]
  exact bern_score_deriv _ _

/-! Fixed-data folding reference. It deliberately considers all input nodes
variable, including those without an active tangent. It is an exact-real
expression model, not a proof of native eager rejection or shape admission. -/
inductive Expr where
  | input : Nat → Expr
  | literal : ℝ → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr

def fixed : Expr → Bool
  | .input _ => false
  | .literal _ => true
  | .add a b | .sub a b | .mul a b => fixed a && fixed b

noncomputable def eval (env : Nat → ℝ) : Expr → ℝ
  | .input i => env i
  | .literal c => c
  | .add a b => eval env a + eval env b
  | .sub a b => eval env a - eval env b
  | .mul a b => eval env a * eval env b

theorem fixed_independent (e : Expr) (x y : Nat → ℝ) (h : fixed e = true) :
    eval x e = eval y e := by
  induction e <;> simp_all [fixed,eval,Bool.and_eq_true]

noncomputable def collapse (e : Expr) : Expr :=
  if fixed e then .literal (eval (fun _ => 0) e) else e

theorem collapse_value (e : Expr) (x : Nat → ℝ) : eval x (collapse e) = eval x e := by
  unfold collapse
  split
  · exact fixed_independent e _ _ ‹fixed e = true›
  · rfl

noncomputable def fold : Expr → Expr
  | .input i => .input i
  | .literal c => .literal c
  | .add a b => collapse (.add (fold a) (fold b))
  | .sub a b => collapse (.sub (fold a) (fold b))
  | .mul a b => collapse (.mul (fold a) (fold b))

theorem fold_value (e : Expr) (x : Nat → ℝ) : eval x (fold e) = eval x e := by
  induction e <;> simp_all [fold,collapse_value,eval]

theorem fixed_deriv_zero (e : Expr) (h : fixed e = true) (x : ℝ → Nat → ℝ) (t : ℝ) :
    HasDerivAt (fun z => eval (x z) e) 0 t := by
  rw [show (fun z => eval (x z) e) = fun _ => eval (x t) e by
    funext z; exact fixed_independent e _ _ h]
  exact hasDerivAt_const _ _

theorem fold_derivative (e : Expr) (x : ℝ → Nat → ℝ) (d t : ℝ)
    (h : HasDerivAt (fun z => eval (x z) e) d t) :
    HasDerivAt (fun z => eval (x z) (fold e)) d t := by
  simpa only [fold_value] using h

/-! Lane scheduling identities for pure pointwise kernels. They also apply
to finite-value checks. Actual pointer ranges and native instruction
semantics still require refinement; horizontal reductions are excluded. -/
theorem lane_map_split (f : α → β) (xs : List α) (k : Nat) :
    (xs.take k).map f ++ (xs.drop k).map f = xs.map f := by
  rw [← List.map_append,List.take_append_drop]

theorem lane_all_split (f : α → Bool) (xs : List α) (k : Nat) :
    ((xs.take k).all f && (xs.drop k).all f) = xs.all f := by
  rw [← List.all_append,List.take_append_drop]

theorem complete_chunk_bound (n base width i : Nat) (h : base + width ≤ n)
    (hi : i < width) : base + i < n := by omega

theorem scalar_tail_disjoint (base width i j : Nat) (hi : i < width) :
    base + i ≠ base + width + j := by omega

end AxiomADResearch.BulkOptimizationContracts
