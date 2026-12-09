import NativeScalarLocal
import NativeTraceBudget
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.IntervalCases

namespace AxiomADResearch.NativeLocalReal
open native_guards NativeScalarLocal NativeV4ScalarFormula NativeTraceBudget

noncomputable def realOps : Operations ℝ := ⟨(·+·),(·-·),(·*·),(·/·),Neg.neg⟩

/-- The ordered local formulas already proved for the extracted Rust kernel,
    instantiated with exact real primitives. This is not a float backend. -/
noncomputable def localReal (op : Nat) (a b c : ℝ) : ScalarLocal ℝ :=
  (localSpec realOps Real.sqrt (fun x y z => x*y+z) op a b c 0 1 2).getD
    ⟨0,(0,0,0),(0,0,0,0,0,0)⟩

noncomputable def gradientReal (op : Nat) (a b c : ℝ) : ℝ × ℝ × ℝ := (localReal op a b c).gradient

noncomputable def contractGradient (g : ℝ × ℝ × ℝ) (da db dc : ℝ) : ℝ :=
  g.1*da + g.2.1*db + g.2.2*dc

noncomputable def contractHessian (h : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (da db dc : ℝ) : ℝ × ℝ × ℝ :=
  let (h00,h01,h02,h11,h12,h22) := h
  (h00*da+h01*db+h02*dc, h01*da+h11*db+h12*dc, h02*da+h12*db+h22*dc)

/-- All nine local exact primal formulas are the independent real targets
    used by the raw arithmetic trace propagation theorem. -/
theorem localReal_value (op : Nat) (a b c : ℝ) (hop : op ≤ 8) :
    (localReal op a b c).value = realOp op a b c := by
  interval_cases op <;> simp [localReal,localSpec,realOps,realOp]

/-- The gradient formula is the derivative along arbitrary differentiable
    operand curves, including repeated operands. The hypothesis covers
    denominator and square-root differentiability domains. -/
theorem localReal_first (op : Nat) (a b c : ℝ → ℝ) (da db dc t : ℝ)
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (hc : HasDerivAt c dc t)
    (hd : realDomain op (a t) (b t)) (hop : op ≤ 8) :
    HasDerivAt (fun s => realOp op (a s) (b s) (c s))
      (contractGradient (gradientReal op (a t) (b t) (c t)) da db dc) t := by
  interval_cases op
  · convert ha.neg using 1
    · rfl
    · simp [contractGradient,gradientReal,localReal,localSpec,realOps]
  · convert ha.mul ha using 1
    · rfl
    · simp [contractGradient,gradientReal,localReal,localSpec,realOps]; ring
  · have hn := hd.1 rfl
    convert ha.inv hn using 1
    · funext s; simp [realOp,one_div]
    · simp [contractGradient,gradientReal,localReal,localSpec,realOps]; field_simp [hn]
  · convert ha.add hb using 1
    · rfl
    · simp [contractGradient,gradientReal,localReal,localSpec,realOps]
  · convert ha.sub hb using 1
    · rfl
    · simp [contractGradient,gradientReal,localReal,localSpec,realOps]; ring
  · convert ha.mul hb using 1
    · rfl
    · simp [contractGradient,gradientReal,localReal,localSpec,realOps]; ring
  · have hn := hd.2.1 rfl
    convert ha.div hb hn using 1
    · rfl
    · simp [contractGradient,gradientReal,localReal,localSpec,realOps]; field_simp [hn]; ring
  · have hn := ne_of_gt (hd.2.2 rfl)
    simpa [realOp,contractGradient,gradientReal,localReal,localSpec,realOps,Function.comp_def] using
      (Real.hasDerivAt_sqrt hn).comp t ha
  · convert (ha.mul hb).add hc using 1
    · rfl
    · simp [contractGradient,gradientReal,localReal,localSpec]; ring

/-- The six stored Hessian entries represent the derivative of all three
    local gradient components along arbitrary operand curves. -/
theorem localReal_second (op : Nat) (a b c : ℝ → ℝ) (da db dc t : ℝ)
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (_hc : HasDerivAt c dc t)
    (hd : realDomain op (a t) (b t)) (hop : op ≤ 8) :
    let h := contractHessian (localReal op (a t) (b t) (c t)).hessian da db dc
    HasDerivAt (fun s => (gradientReal op (a s) (b s) (c s)).1) h.1 t ∧
    HasDerivAt (fun s => (gradientReal op (a s) (b s) (c s)).2.1) h.2.1 t ∧
    HasDerivAt (fun s => (gradientReal op (a s) (b s) (c s)).2.2) h.2.2 t := by
  dsimp only
  interval_cases op
  · simpa [contractHessian,gradientReal,localReal,localSpec,realOps] using
      And.intro (hasDerivAt_const t (-1:ℝ)) (And.intro (hasDerivAt_const t (0:ℝ)) (hasDerivAt_const t (0:ℝ)))
  · simpa [contractHessian,gradientReal,localReal,localSpec,realOps] using
      And.intro (ha.const_mul 2) (And.intro (hasDerivAt_const t (0:ℝ)) (hasDerivAt_const t (0:ℝ)))
  · have hn := hd.1 rfl
    refine ⟨?_,?_,?_⟩
    · have h := (ha.inv hn).neg.mul (ha.inv hn)
      convert h using 1
      · funext s; simp [gradientReal,localReal,localSpec,realOps,one_div]
      · simp [contractHessian,localReal,localSpec,realOps]; field_simp [hn]; ring
    · simpa [contractHessian,gradientReal,localReal,localSpec,realOps] using hasDerivAt_const t (0:ℝ)
    · simpa [contractHessian,gradientReal,localReal,localSpec,realOps] using hasDerivAt_const t (0:ℝ)
  · simpa [contractHessian,gradientReal,localReal,localSpec,realOps] using
      And.intro (hasDerivAt_const t (1:ℝ)) (And.intro (hasDerivAt_const t (1:ℝ)) (hasDerivAt_const t (0:ℝ)))
  · simpa [contractHessian,gradientReal,localReal,localSpec,realOps] using
      And.intro (hasDerivAt_const t (1:ℝ)) (And.intro (hasDerivAt_const t (-1:ℝ)) (hasDerivAt_const t (0:ℝ)))
  · simpa [contractHessian,gradientReal,localReal,localSpec,realOps] using
      And.intro hb (And.intro ha (hasDerivAt_const t (0:ℝ)))
  · have hn := hd.2.1 rfl
    refine ⟨?_,?_,?_⟩
    · convert hb.inv hn using 1
      · funext s; simp [gradientReal,localReal,localSpec,realOps,one_div]
      · simp [contractHessian,localReal,localSpec,realOps]; field_simp [hn]
    · convert (ha.div hb hn).neg.div hb hn using 1
      · funext s; simp [gradientReal,localReal,localSpec,realOps]
      · simp [contractHessian,localReal,localSpec,realOps]; field_simp [hn]; ring
    · simpa [contractHessian,gradientReal,localReal,localSpec,realOps] using hasDerivAt_const t (0:ℝ)
  · have hp := hd.2.2 rfl
    have hs : Real.sqrt (a t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
    have hn : 2 * Real.sqrt (a t) ≠ 0 := mul_ne_zero (by norm_num) hs
    refine ⟨?_,?_,?_⟩
    · have h := (((Real.hasDerivAt_sqrt (ne_of_gt hp)).comp t ha).const_mul 2).inv hn
      convert h using 1
      · funext s; simp [gradientReal,localReal,localSpec,realOps,one_div]
      · simp [contractHessian,localReal,localSpec,realOps]
        field_simp [ne_of_gt hp,hs]
        rw [Real.sq_sqrt hp.le]
    · simpa [contractHessian,gradientReal,localReal,localSpec,realOps] using hasDerivAt_const t (0:ℝ)
    · simpa [contractHessian,gradientReal,localReal,localSpec,realOps] using hasDerivAt_const t (0:ℝ)
  · simpa [contractHessian,gradientReal,localReal,localSpec,realOps] using
      And.intro hb (And.intro ha (hasDerivAt_const t (1:ℝ)))

end AxiomADResearch.NativeLocalReal
