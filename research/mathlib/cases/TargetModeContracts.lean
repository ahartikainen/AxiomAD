import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace AxiomADResearch.TargetModeContracts
open scoped BigOperators

/-- The mask must be derived from the particular density overload and call
    notation, not from numeric zeros at a single parameter point. -/
noncomputable def target {n : Nat} (terms : Fin n → ℝ → ℝ) (keep : Fin n → Bool) (x : ℝ) : ℝ :=
  ∑ i, if keep i then terms i x else 0

noncomputable def omitted {n : Nat} (terms : Fin n → ℝ → ℝ) (keep : Fin n → Bool) (x : ℝ) : ℝ :=
  ∑ i, if keep i then 0 else terms i x

theorem target_partition {n : Nat} (terms : Fin n → ℝ → ℝ) (keep : Fin n → Bool) (x : ℝ) :
    (∑ i, terms i x) = target terms keep x + omitted terms keep x := by
  unfold target omitted
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases keep i <;> simp

theorem omitted_independent {n : Nat} (terms : Fin n → ℝ → ℝ) (keep : Fin n → Bool)
    (h : ∀ i, keep i = false → ∀ x y, terms i x = terms i y) (x y : ℝ) :
    omitted terms keep x = omitted terms keep y := by
  unfold omitted
  apply Finset.sum_congr rfl
  intro i _
  cases hk : keep i
  · simp [h i hk x y]
  · simp

theorem prepared_full {n : Nat} (terms : Fin n → ℝ → ℝ) (keep : Fin n → Bool)
    (h : ∀ i, keep i = false → ∀ x y, terms i x = terms i y) (x x₀ : ℝ) :
    (∑ i, terms i x) = target terms keep x + omitted terms keep x₀ := by
  rw [target_partition terms keep x, omitted_independent terms keep h x x₀]

theorem prepared_full_derivative {n : Nat} (terms : Fin n → ℝ → ℝ) (keep : Fin n → Bool)
    (h : ∀ i, keep i = false → ∀ x y, terms i x = terms i y) (x x₀ d : ℝ)
    (hd : HasDerivAt (target terms keep) d x) : HasDerivAt (fun t => ∑ i, terms i t) d x := by
  have he : (fun t => ∑ i, terms i t) = fun t => target terms keep t + omitted terms keep x₀ := by
    funext t
    exact prepared_full terms keep h t x₀
  rw [he]
  exact hd.add_const _

theorem prepared_full_deriv_eq {n : Nat} (terms : Fin n → ℝ → ℝ) (keep : Fin n → Bool)
    (h : ∀ i, keep i = false → ∀ x y, terms i x = terms i y) :
    deriv (fun t => ∑ i, terms i t) = deriv (target terms keep) := by
  have he : (fun t => ∑ i, terms i t) = fun t => target terms keep t + omitted terms keep 0 := by
    funext t
    exact prepared_full terms keep h t 0
  rw [he]
  funext t
  exact deriv_add_const _

theorem prepared_full_second_eq {n : Nat} (terms : Fin n → ℝ → ℝ) (keep : Fin n → Bool)
    (h : ∀ i, keep i = false → ∀ x y, terms i x = terms i y) :
    deriv (deriv (fun t => ∑ i, terms i t)) = deriv (deriv (target terms keep)) := by
  rw [prepared_full_deriv_eq terms keep h]

theorem broadcast_sum (n : Nat) (x : ℝ) : (∑ _ : Fin n, x) = (n : ℝ) * x := by
  simp

theorem hoist_log_scale (n : Nat) (s : ℝ) : (∑ _ : Fin n, Real.log s) = (n : ℝ) * Real.log s :=
  broadcast_sum n _

theorem hoist_log_scale_derivative (n : Nat) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun x => ∑ _ : Fin n, Real.log x) ((n : ℝ) * s⁻¹) s := by
  have he : (fun x => ∑ _ : Fin n, Real.log x) = fun x => (n : ℝ) * Real.log x := by
    funext x
    exact hoist_log_scale n x
  rw [he]
  exact (Real.hasDerivAt_log (ne_of_gt hs)).const_mul _

theorem hoist_residual_scale (n : Nat) (s : ℝ) (r : Fin n → ℝ) :
    (∑ i, (r i * s⁻¹)^2) = s⁻¹ ^ 2 * ∑ i, (r i)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end AxiomADResearch.TargetModeContracts
