import JointJetReference
import ScalarJetAlgebra

namespace AxiomADResearch.JointJetComposition
open JointJetReference FiniteJetCertificates ScalarJetAlgebra
open BinaryRangeReduction StableRangeCertificates SignedIntervalCertificates
open Filter
open scoped Topology BigOperators
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

noncomputable def composeExact (outer : ScalarJet ℝ) (inner : Jet n ℝ) : Jet n ℝ :=
  ⟨outer.value,fun i => outer.first*inner.grad i,
    fun i k => outer.second*inner.grad i*inner.grad k+outer.first*inner.hess i k⟩

def composeBounds (outer : ScalarJet Bounds) (inner : Jet n Bounds) : Jet n Bounds :=
  ⟨outer.value,fun i => product outer.first (inner.grad i),
    fun i k => add (product (product outer.second (inner.grad i)) (inner.grad k))
      (product outer.first (inner.hess i k))⟩

theorem compose_bounds_sound (outer : ScalarJet Bounds) (inner : Jet n Bounds)
    (a : ScalarJet ℝ) (j : Jet n ℝ) (ha : outer.encloses a) (hj : inner.encloses j) :
    (composeBounds outer inner).encloses (composeExact a j) := by
  refine ⟨ha.1,fun i => product_sound _ _ _ _ ha.2.1 (hj.2.1 i),?_⟩
  intro i k
  exact add_sound _ _ _ _ (product_sound _ _ _ _ (product_sound _ _ _ _ ha.2.2 (hj.2.1 i)) (hj.2.1 k))
    (product_sound _ _ _ _ ha.2.1 (hj.2.2 i k))

/-- Actual multivariate second-order chain rule, including the Hessian of
    the inner function and the local differentiability of both functions. -/
theorem compose_joint {f : E → ℝ} {g : ℝ → ℝ} {e : Fin n → E} {x : E} {j : Jet n ℝ}
    {a : ScalarJet ℝ} (hf : IsJointJet f e x j) (hg : IsJet g (f x) a) :
    IsJointJet (fun q => g (f q)) e x (composeExact a j) := by
  have hdf := hf.local_diff.self_of_nhds.hasFDerivAt
  have hn := hdf.continuousAt.eventually hg.local_diff
  have he (i : Fin n) : coordinateGradient (fun q => g (f q)) e i =ᶠ[𝓝 x]
      fun q => deriv g (f q)*coordinateGradient f e i q := by
    filter_upwards [hf.local_diff,hn] with q hq hqg
    have hd := hqg.hasDerivAt.comp_hasFDerivAt q hq.hasFDerivAt
    change fderiv ℝ (g ∘ f) q (e i) = deriv g (f q) * fderiv ℝ f q (e i)
    rw [hd.fderiv]
    rfl
  have hd (i : Fin n) := ((hg.second_deriv.comp_hasFDerivAt x hdf).mul (hf.grad_diff i).hasFDerivAt).congr_of_eventuallyEq (he i)
  refine ⟨hg.value_eq,?_,?_,fun i => (hd i).differentiableAt,?_⟩
  · filter_upwards [hf.local_diff,hn] with q hq hqg
    exact hqg.comp q hq
  · intro i
    rw [(he i).self_of_nhds]
    simp [composeExact,hf.grad_eq,hg.first_deriv.deriv]
  · intro i k
    rw [(hd i).fderiv]
    simp only [composeExact,hf.grad_eq,hf.hess_eq,coordinateGradient,hg.first_deriv.deriv,
      add_apply,smul_apply,smul_eq_mul,Function.comp_apply]
    ring

theorem compose_numerical_joint {f : E → ℝ} {g : ℝ → ℝ} {e : Fin n → E} {x : E} {j : Jet n ℝ}
    {a : ScalarJet ℝ} (hf : IsJointJet f e x j) (hg : IsJet g (f x) a)
    (outer : ScalarJet Bounds) (inner : Jet n Bounds) (ha : outer.encloses a) (hj : inner.encloses j) :
    ∃ k, IsJointJet (fun q => g (f q)) e x k ∧ (composeBounds outer inner).encloses k :=
  ⟨composeExact a j,compose_joint hf hg,compose_bounds_sound outer inner a j ha hj⟩

noncomputable def plusExact (a b : Jet n ℝ) : Jet n ℝ :=
  ⟨a.value+b.value,fun i => a.grad i+b.grad i,fun i k => a.hess i k+b.hess i k⟩
def plusBounds (a b : Jet n Bounds) : Jet n Bounds :=
  ⟨add a.value b.value,fun i => add (a.grad i) (b.grad i),fun i k => add (a.hess i k) (b.hess i k)⟩

theorem plus_bounds_sound (a b : Jet n Bounds) (u v : Jet n ℝ) (hu : a.encloses u) (hv : b.encloses v) :
    (plusBounds a b).encloses (plusExact u v) :=
  ⟨add_sound _ _ _ _ hu.1 hv.1,fun i => add_sound _ _ _ _ (hu.2.1 i) (hv.2.1 i),
    fun i k => add_sound _ _ _ _ (hu.2.2 i k) (hv.2.2 i k)⟩

theorem plus_joint {f g : E → ℝ} {e : Fin n → E} {x : E} {u v : Jet n ℝ}
    (hf : IsJointJet f e x u) (hg : IsJointJet g e x v) :
    IsJointJet (fun q => f q+g q) e x (plusExact u v) := by
  have he (i : Fin n) : coordinateGradient (fun q => f q+g q) e i =ᶠ[𝓝 x]
      fun q => coordinateGradient f e i q+coordinateGradient g e i q := by
    filter_upwards [hf.local_diff,hg.local_diff] with q hq hqg
    change fderiv ℝ (f+g) q (e i) = fderiv ℝ f q (e i)+fderiv ℝ g q (e i)
    rw [(hq.hasFDerivAt.add hqg.hasFDerivAt).fderiv]
    rfl
  have hd (i : Fin n) := ((hf.grad_diff i).hasFDerivAt.add (hg.grad_diff i).hasFDerivAt).congr_of_eventuallyEq (he i)
  refine ⟨by simp [plusExact,hf.value_eq,hg.value_eq],?_,?_,fun i => (hd i).differentiableAt,?_⟩
  · filter_upwards [hf.local_diff,hg.local_diff] with q hq hqg
    exact hq.add hqg
  · intro i; simp only [plusExact,hf.grad_eq,hg.grad_eq,(he i).self_of_nhds]
  · intro i k; simp only [plusExact,hf.hess_eq,hg.hess_eq,(hd i).fderiv,add_apply]

noncomputable def productExact (a b : Jet n ℝ) : Jet n ℝ :=
  ⟨a.value*b.value,fun i => a.value*b.grad i+b.value*a.grad i,
    fun i k => a.value*b.hess i k+b.value*a.hess i k+a.grad k*b.grad i+b.grad k*a.grad i⟩
def productBounds (a b : Jet n Bounds) : Jet n Bounds :=
  ⟨product a.value b.value,fun i => add (product a.value (b.grad i)) (product b.value (a.grad i)),
    fun i k => add (add (add (product a.value (b.hess i k)) (product b.value (a.hess i k)))
      (product (a.grad k) (b.grad i))) (product (b.grad k) (a.grad i))⟩

theorem product_bounds_sound (a b : Jet n Bounds) (u v : Jet n ℝ) (hu : a.encloses u) (hv : b.encloses v) :
    (productBounds a b).encloses (productExact u v) := by
  refine ⟨product_sound _ _ _ _ hu.1 hv.1,?_,?_⟩
  · intro i; exact add_sound _ _ _ _ (product_sound _ _ _ _ hu.1 (hv.2.1 i)) (product_sound _ _ _ _ hv.1 (hu.2.1 i))
  · intro i k
    exact add_sound _ _ _ _ (add_sound _ _ _ _ (add_sound _ _ _ _ (product_sound _ _ _ _ hu.1 (hv.2.2 i k))
      (product_sound _ _ _ _ hv.1 (hu.2.2 i k))) (product_sound _ _ _ _ (hu.2.1 k) (hv.2.1 i)))
      (product_sound _ _ _ _ (hv.2.1 k) (hu.2.1 i))

theorem product_joint {f g : E → ℝ} {e : Fin n → E} {x : E} {u v : Jet n ℝ}
    (hf : IsJointJet f e x u) (hg : IsJointJet g e x v) :
    IsJointJet (fun q => f q*g q) e x (productExact u v) := by
  have hdf := hf.local_diff.self_of_nhds.hasFDerivAt
  have hdg := hg.local_diff.self_of_nhds.hasFDerivAt
  have he (i : Fin n) : coordinateGradient (fun q => f q*g q) e i =ᶠ[𝓝 x]
      fun q => f q*coordinateGradient g e i q+g q*coordinateGradient f e i q := by
    filter_upwards [hf.local_diff,hg.local_diff] with q hq hqg
    change fderiv ℝ (f*g) q (e i) = f q*fderiv ℝ g q (e i)+g q*fderiv ℝ f q (e i)
    rw [(hq.hasFDerivAt.mul hqg.hasFDerivAt).fderiv]
    rfl
  have hd (i : Fin n) := ((hdf.mul (hg.grad_diff i).hasFDerivAt).add
    (hdg.mul (hf.grad_diff i).hasFDerivAt)).congr_of_eventuallyEq (he i)
  refine ⟨by simp [productExact,hf.value_eq,hg.value_eq],?_,?_,fun i => (hd i).differentiableAt,?_⟩
  · filter_upwards [hf.local_diff,hg.local_diff] with q hq hqg
    exact hq.mul hqg
  · intro i; simp only [productExact,hf.value_eq,hg.value_eq,hf.grad_eq,hg.grad_eq,(he i).self_of_nhds]
  · intro i k
    simp only [productExact,hf.value_eq,hg.value_eq,hf.grad_eq,hg.grad_eq,hf.hess_eq,hg.hess_eq,
      coordinateGradient,(hd i).fderiv,add_apply,smul_apply,smul_eq_mul]
    ring

/-- A fixed linear form has zero Hessian. This provides a leaf contract for
    inputs, affine maps and fixed-data linear operators. -/
theorem linear_joint (L : E →L[ℝ] ℝ) (c : ℝ) (e : Fin n → E) (x : E) :
    IsJointJet (fun q => L q+c) e x ⟨L x+c,fun i => L (e i),fun _ _ => 0⟩ := by
  have hd (q : E) := (L.hasFDerivAt (x := q)).add_const c
  have he (i : Fin n) : coordinateGradient (fun q => L q+c) e i = fun _ => L (e i) := by
    funext q; simp only [coordinateGradient,(hd q).fderiv]
  refine ⟨rfl,Eventually.of_forall fun q => (hd q).differentiableAt,?_,?_,?_⟩
  · intro i; rw [he i]
  · intro i; rw [he i]; exact differentiableAt_const _
  · intro i k; rw [he i]; simp

end AxiomADResearch.JointJetComposition
