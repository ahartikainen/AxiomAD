import FiniteJetCertificates
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace AxiomADResearch.ScalarJetAlgebra
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open Real Filter Set
open scoped Topology
set_option maxHeartbeats 600000

/-- A second-order scalar jet. The numerical counterpart encloses all three
    components, including the derivative at the actual (not rounded) input. -/
structure ScalarJet (α : Type) where
  value : α
  first : α
  second : α

def ScalarJet.encloses (b : ScalarJet Bounds) (j : ScalarJet ℝ) : Prop :=
  b.value.encloses j.value ∧ b.first.encloses j.first ∧ b.second.encloses j.second

/-- The extra local differentiability field is essential: Mathlib's totalized
    `deriv` alone need not describe the derivative on a neighborhood. -/
structure IsJet (f : ℝ → ℝ) (x : ℝ) (j : ScalarJet ℝ) : Prop where
  value_eq : j.value = f x
  first_deriv : HasDerivAt f j.first x
  second_deriv : HasDerivAt (deriv f) j.second x
  local_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y

/-- Package a derivative field which is correct on an actual neighborhood. -/
theorem jet_of_field (f d : ℝ → ℝ) (x dd : ℝ)
    (h : ∀ᶠ y in 𝓝 x, HasDerivAt f (d y) y) (hd : HasDerivAt d dd x) :
    IsJet f x ⟨f x,d x,dd⟩ := by
  refine ⟨rfl,h.self_of_nhds,?_,h.mono fun _ hy => hy.differentiableAt⟩
  apply hd.congr_of_eventuallyEq
  filter_upwards [h] with y hy
  exact hy.deriv

/-- Equality on a neighborhood preserves both derivative orders. -/
theorem jet_congr {f g : ℝ → ℝ} {x : ℝ} {j : ScalarJet ℝ}
    (h : IsJet f x j) (he : g =ᶠ[𝓝 x] f) : IsJet g x j := by
  have hd : deriv g =ᶠ[𝓝 x] deriv f := by
    filter_upwards [he.eventuallyEq_nhds] with y hy
    exact hy.deriv_eq
  refine ⟨h.value_eq.trans he.self_of_nhds.symm,h.first_deriv.congr_of_eventuallyEq he, h.second_deriv.congr_of_eventuallyEq hd,?_⟩
  filter_upwards [h.local_diff,he.eventuallyEq_nhds] with y hy hye
  exact hy.congr_of_eventuallyEq hye

noncomputable def addExact (a b : ScalarJet ℝ) : ScalarJet ℝ :=
  ⟨a.value+b.value,a.first+b.first,a.second+b.second⟩
def addBounds (a b : ScalarJet Bounds) : ScalarJet Bounds :=
  ⟨add a.value b.value,add a.first b.first,add a.second b.second⟩

theorem add_jet {f g : ℝ → ℝ} {x : ℝ} {a b : ScalarJet ℝ}
    (ha : IsJet f x a) (hb : IsJet g x b) : IsJet (fun t => f t+g t) x (addExact a b) := by
  refine ⟨by simp [addExact,ha.value_eq,hb.value_eq],ha.first_deriv.add hb.first_deriv,?_,?_⟩
  · apply (ha.second_deriv.add hb.second_deriv).congr_of_eventuallyEq
    filter_upwards [ha.local_diff,hb.local_diff] with t hf hg
    exact (hf.hasDerivAt.add hg.hasDerivAt).deriv
  · filter_upwards [ha.local_diff,hb.local_diff] with t hf hg
    exact hf.add hg

theorem add_bounds_sound {a b : ScalarJet Bounds} {u v : ScalarJet ℝ}
    (ha : a.encloses u) (hb : b.encloses v) : (addBounds a b).encloses (addExact u v) :=
  ⟨add_sound _ _ _ _ ha.1 hb.1,add_sound _ _ _ _ ha.2.1 hb.2.1,add_sound _ _ _ _ ha.2.2 hb.2.2⟩

noncomputable def negExact (a : ScalarJet ℝ) : ScalarJet ℝ := ⟨-a.value,-a.first,-a.second⟩
def negBounds (a : ScalarJet Bounds) : ScalarJet Bounds := ⟨neg a.value,neg a.first,neg a.second⟩

theorem neg_jet {f : ℝ → ℝ} {x : ℝ} {a : ScalarJet ℝ} (ha : IsJet f x a) :
    IsJet (fun t => -f t) x (negExact a) := by
  refine ⟨by simp [negExact,ha.value_eq],ha.first_deriv.neg,?_,ha.local_diff.mono fun _ h => h.neg⟩
  apply ha.second_deriv.neg.congr_of_eventuallyEq
  filter_upwards [ha.local_diff] with t ht
  exact ht.hasDerivAt.neg.deriv

theorem neg_bounds_sound {a : ScalarJet Bounds} {u : ScalarJet ℝ} (ha : a.encloses u) :
    (negBounds a).encloses (negExact u) :=
  ⟨neg_sound _ _ ha.1,neg_sound _ _ ha.2.1,neg_sound _ _ ha.2.2⟩

noncomputable def mulExact (a b : ScalarJet ℝ) : ScalarJet ℝ :=
  ⟨a.value*b.value,a.first*b.value+a.value*b.first,
   a.second*b.value+2*a.first*b.first+a.value*b.second⟩
def mulBounds (a b : ScalarJet Bounds) : ScalarJet Bounds :=
  ⟨product a.value b.value,add (product a.first b.value) (product a.value b.first),
   add (add (product a.second b.value) (scale (product a.first b.first) 2)) (product a.value b.second)⟩

theorem mul_jet {f g : ℝ → ℝ} {x : ℝ} {a b : ScalarJet ℝ}
    (ha : IsJet f x a) (hb : IsJet g x b) : IsJet (fun t => f t*g t) x (mulExact a b) := by
  have ha' := ha.first_deriv.deriv
  have hb' := hb.first_deriv.deriv
  refine ⟨by simp [mulExact,ha.value_eq,hb.value_eq],?_,?_,?_⟩
  · simpa [mulExact,ha.value_eq,hb.value_eq] using ha.first_deriv.fun_mul hb.first_deriv
  · have h := (ha.second_deriv.mul hb.first_deriv).add (ha.first_deriv.mul hb.second_deriv)
    have he : deriv (fun t => f t*g t) =ᶠ[𝓝 x] fun t => deriv f t*g t+f t*deriv g t := by
      filter_upwards [ha.local_diff,hb.local_diff] with t hf hg
      exact (hf.hasDerivAt.mul hg.hasDerivAt).deriv
    convert h.congr_of_eventuallyEq he using 1
    simp only [mulExact,ha.value_eq,hb.value_eq,ha',hb']
    ring
  · filter_upwards [ha.local_diff,hb.local_diff] with t hf hg
    exact hf.mul hg

theorem mul_bounds_sound {a b : ScalarJet Bounds} {u v : ScalarJet ℝ}
    (ha : a.encloses u) (hb : b.encloses v) : (mulBounds a b).encloses (mulExact u v) := by
  refine ⟨product_sound _ _ _ _ ha.1 hb.1,
    add_sound _ _ _ _ (product_sound _ _ _ _ ha.2.1 hb.1) (product_sound _ _ _ _ ha.1 hb.2.1),?_⟩
  have h := add_sound _ _ _ _ (add_sound _ _ _ _ (product_sound _ _ _ _ ha.2.2 hb.1)
    (scale_sound _ 2 _ (product_sound _ _ _ _ ha.2.1 hb.2.1))) (product_sound _ _ _ _ ha.1 hb.2.2)
  simpa only [mulBounds,mulExact,Rat.cast_ofNat,mul_assoc] using h

noncomputable def compExact (a b : ScalarJet ℝ) : ScalarJet ℝ :=
  ⟨a.value,a.first*b.first,a.second*b.first^2+a.first*b.second⟩
def compBounds (a b : ScalarJet Bounds) : ScalarJet Bounds :=
  ⟨a.value,product a.first b.first,
   add (product a.second (product b.first b.first)) (product a.first b.second)⟩

/-- Actual second-order chain rule, not just a contraction of assumed partials. -/
theorem comp_jet {f g : ℝ → ℝ} {x : ℝ} {a b : ScalarJet ℝ}
    (ha : IsJet f (g x) a) (hb : IsJet g x b) : IsJet (fun t => f (g t)) x (compExact a b) := by
  have hnear := hb.first_deriv.continuousAt.eventually ha.local_diff
  refine ⟨ha.value_eq,ha.first_deriv.comp x hb.first_deriv,?_,?_⟩
  · have he : deriv (fun t => f (g t)) =ᶠ[𝓝 x] fun t => deriv f (g t)*deriv g t := by
      filter_upwards [hb.local_diff,hnear] with t hg hf
      exact (hf.hasDerivAt.comp t hg.hasDerivAt).deriv
    have h := (ha.second_deriv.comp x hb.first_deriv).mul hb.second_deriv
    convert h.congr_of_eventuallyEq he using 1
    simp only [compExact,Function.comp_apply,ha.first_deriv.deriv,hb.first_deriv.deriv]
    ring
  · filter_upwards [hb.local_diff,hnear] with t hg hf
    exact hf.comp t hg

theorem comp_bounds_sound {a b : ScalarJet Bounds} {u v : ScalarJet ℝ}
    (ha : a.encloses u) (hb : b.encloses v) : (compBounds a b).encloses (compExact u v) := by
  refine ⟨ha.1,product_sound _ _ _ _ ha.2.1 hb.2.1,?_⟩
  simpa only [compBounds,compExact,pow_two] using add_sound _ _ _ _
    (product_sound _ _ _ _ ha.2.2 (product_sound _ _ _ _ hb.2.1 hb.2.1)) (product_sound _ _ _ _ ha.2.1 hb.2.2)

/-- Direct interpretation of constants avoids interval widening for fixed data. -/
def point (q : ℚ) : Bounds := ⟨q,q⟩
theorem point_sound (q : ℚ) : (point q).encloses (q:ℝ) := ⟨le_rfl,le_rfl⟩

end AxiomADResearch.ScalarJetAlgebra
