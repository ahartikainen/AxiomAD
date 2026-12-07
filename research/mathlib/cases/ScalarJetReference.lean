module
public import RationalLogBounds
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

namespace AxiomADResearch.ScalarJetReference
open RationalQuadrature Filter Set
open scoped Topology

-- Module-mode port of the scalar jet contract from round 24.
/-- A second-order scalar jet. The numerical counterpart encloses all three
    components, including the derivative at the actual (not rounded) input. -/
structure ScalarJet (α : Type) where
  value : α
  first : α
  second : α
  deriving Repr

def ScalarJet.encloses (b : ScalarJet Interval) (j : ScalarJet ℝ) : Prop :=
  Encloses b.value j.value ∧ Encloses b.first j.first ∧ Encloses b.second j.second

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

end AxiomADResearch.ScalarJetReference
