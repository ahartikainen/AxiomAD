import FiniteJetCertificates
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AxiomADResearch.JointJetReference
open FiniteJetCertificates BinaryRangeReduction
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The basis is explicit. No claim is made about directions outside its span.
    In the pair and triple applications it is the standard coordinate basis. -/
noncomputable def coordinateGradient (f : E → ℝ) (e : Fin n → E) (i : Fin n) (x : E) : ℝ :=
  fderiv ℝ f x (e i)

structure IsJointJet (f : E → ℝ) (e : Fin n → E) (x : E) (j : Jet n ℝ) : Prop where
  value_eq : j.value = f x
  local_diff : ∀ᶠ q in 𝓝 x, DifferentiableAt ℝ f q
  grad_eq : ∀ i, j.grad i = coordinateGradient f e i x
  grad_diff : ∀ i, DifferentiableAt ℝ (coordinateGradient f e i) x
  hess_eq : ∀ i k, j.hess i k = fderiv ℝ (coordinateGradient f e i) x (e k)

/-- Construct the joint contract directly from actual derivative maps. -/
theorem joint_of_maps (f : E → ℝ) (e : Fin n → E) (x : E) (j : Jet n ℝ)
    (d : E →L[ℝ] ℝ) (H : Fin n → E →L[ℝ] ℝ)
    (hv : j.value = f x) (hl : ∀ᶠ q in 𝓝 x, DifferentiableAt ℝ f q)
    (hd : HasFDerivAt f d x) (hg : ∀ i, j.grad i = d (e i))
    (hh : ∀ i, HasFDerivAt (coordinateGradient f e i) (H i) x)
    (he : ∀ i k, j.hess i k = H i (e k)) : IsJointJet f e x j := by
  refine ⟨hv,hl,?_,fun i => (hh i).differentiableAt,?_⟩
  · intro i; simpa only [coordinateGradient,hd.fderiv] using hg i
  · intro i k; rw [(hh i).fderiv]; exact he i k

/-- The derivative of the actual coordinate gradient in a finite span. -/
theorem exact_hvp {f : E → ℝ} {e : Fin n → E} {x : E} {j : Jet n ℝ}
    (h : IsJointJet f e x j) (v : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (coordinateGradient f e i) x (∑ k, v k • e k) = ∑ k, v k * j.hess i k := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,← h.hess_eq i k,smul_eq_mul]

theorem exact_jvp {f : E → ℝ} {e : Fin n → E} {x : E} {j : Jet n ℝ}
    (h : IsJointJet f e x j) (v : Fin n → ℝ) :
    fderiv ℝ f x (∑ k, v k • e k) = ∑ k, v k * j.grad k := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,smul_eq_mul,h.grad_eq k]
  rfl

theorem numerical_value {f : E → ℝ} {e : Fin n → E} {x : E} {j : Jet n ℝ}
    (h : IsJointJet f e x j) (b : Jet n Bounds) (hb : b.encloses j) :
    b.value.encloses (f x) := h.value_eq ▸ hb.1

theorem numerical_gradient {f : E → ℝ} {e : Fin n → E} {x : E} {j : Jet n ℝ}
    (h : IsJointJet f e x j) (b : Jet n Bounds) (hb : b.encloses j) (i : Fin n) :
    (b.grad i).encloses (coordinateGradient f e i x) := h.grad_eq i ▸ hb.2.1 i

theorem numerical_hessian {f : E → ℝ} {e : Fin n → E} {x : E} {j : Jet n ℝ}
    (h : IsJointJet f e x j) (b : Jet n Bounds) (hb : b.encloses j) (i k : Fin n) :
    (b.hess i k).encloses (fderiv ℝ (coordinateGradient f e i) x (e k)) := h.hess_eq i k ▸ hb.2.2 i k

theorem numerical_jvp {f : E → ℝ} {e : Fin n → E} {x : E} {j : Jet n ℝ}
    (h : IsJointJet f e x j) (b : Jet n Bounds) (hb : b.encloses j) (v : Fin n → ℚ) :
    (curveFirst b v).encloses (fderiv ℝ f x (∑ k, (v k:ℝ) • e k)) := by
  rw [exact_jvp h]
  exact curve_first_sound b j v hb

theorem numerical_hvp {f : E → ℝ} {e : Fin n → E} {x : E} {j : Jet n ℝ}
    (h : IsJointJet f e x j) (b : Jet n Bounds) (hb : b.encloses j) (v : Fin n → ℚ) (i : Fin n) :
    (hvpBounds b v i).encloses (fderiv ℝ (coordinateGradient f e i) x (∑ k, (v k:ℝ) • e k)) := by
  rw [exact_hvp h]
  exact hvp_bounds_sound b j v i hb

/-- Complement correctness on an actual neighborhood. -/
theorem complement_joint {f : E → ℝ} {e : Fin n → E} {x : E} {j : Jet n ℝ}
    (h : IsJointJet f e x j) : IsJointJet (fun q => 1-f q) e x (upper j) := by
  have he (i : Fin n) : coordinateGradient (fun q => 1-f q) e i =ᶠ[𝓝 x]
      fun q => -coordinateGradient f e i q := by
    filter_upwards [h.local_diff] with q hq
    simp only [coordinateGradient,(hq.hasFDerivAt.const_sub 1).fderiv,neg_apply]
  have hd (i : Fin n) := (h.grad_diff i).hasFDerivAt.neg.congr_of_eventuallyEq (he i)
  refine ⟨by simp [upper,h.value_eq],h.local_diff.mono fun _ hq => hq.const_sub 1,?_,fun i => (hd i).differentiableAt,?_⟩
  · intro i; simp only [upper,h.grad_eq,← (he i).self_of_nhds]
  · intro i k
    rw [(hd i).fderiv]
    simp [upper,h.hess_eq]

noncomputable def logExact {n : ℕ} (j : Jet n ℝ) : Jet n ℝ :=
  ⟨Real.log j.value,fun i => j.grad i/j.value,
    fun i k => j.hess i k/j.value-j.grad i*j.grad k/j.value^2⟩

theorem log_joint {f : E → ℝ} {e : Fin n → E} {x : E} {j : Jet n ℝ}
    (h : IsJointJet f e x j) (hp : 0 < j.value) :
    IsJointJet (fun q => Real.log (f q)) e x (logExact j) := by
  have hx : 0 < f x := h.value_eq ▸ hp
  have hdf := h.local_diff.self_of_nhds.hasFDerivAt
  have hn := continuousAt_const.eventually_lt hdf.continuousAt hx
  have he (i : Fin n) : coordinateGradient (fun q => Real.log (f q)) e i =ᶠ[𝓝 x]
      fun q => (f q)⁻¹ * coordinateGradient f e i q := by
    filter_upwards [h.local_diff,hn] with q hq hpos
    simp only [coordinateGradient,(hq.hasFDerivAt.log hpos.ne').fderiv,smul_apply,smul_eq_mul]
  have hi := (hasDerivAt_inv hx.ne').comp_hasFDerivAt x hdf
  have hd (i : Fin n) := (hi.mul (h.grad_diff i).hasFDerivAt).congr_of_eventuallyEq (he i)
  refine ⟨by simp [logExact,h.value_eq],?_,?_,fun i => (hd i).differentiableAt,?_⟩
  · filter_upwards [h.local_diff,hn] with q hq hpos
    exact hq.log hpos.ne'
  · intro i
    rw [(he i).self_of_nhds]
    simp only [logExact,h.value_eq,h.grad_eq]
    rw [div_eq_mul_inv,mul_comm]
  · intro i k
    rw [(hd i).fderiv]
    simp only [logExact,h.value_eq,h.grad_eq,h.hess_eq,coordinateGradient,
      add_apply,smul_apply,smul_eq_mul,Function.comp_apply]
    field_simp [hx.ne']
    ring

/-- A numerical log certificate bounds the actual derivative coordinates of
    the joint log probability, not merely an algebraic array. -/
theorem numerical_log_coordinate {f : E → ℝ} {e : Fin n → E} {x : E} {j : Jet n ℝ}
    (h : IsJointJet f e x j) (b : Jet n Bounds) (hb : b.encloses j) (i k : Fin n)
    (order : ℕ) (out : LogCoordinate) (hc : logCoordinate b i k order = some out) :
    out.value.encloses (Real.log (f x)) ∧
    out.di.encloses (coordinateGradient (fun q => Real.log (f q)) e i x) ∧
    out.dj.encloses (coordinateGradient (fun q => Real.log (f q)) e k x) ∧
    out.dij.encloses (fderiv ℝ (coordinateGradient (fun q => Real.log (f q)) e i) x (e k)) := by
  obtain ⟨hp,hv,hi,hk,hh⟩ := log_coordinate_sound b j i k order out hb hc
  have hj := log_joint h hp
  exact ⟨hj.value_eq ▸ hv,hj.grad_eq i ▸ hi,hj.grad_eq k ▸ hk,hj.hess_eq i k ▸ hh⟩

end AxiomADResearch.JointJetReference
