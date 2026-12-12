import NativeRoundedReverse
import Wave1PartsUnique

/-! 151-native-admission: Global nearest-even magnitude selection including the virtual overflow neighbour.. Exploratory statement; not a native L4 certificate. -/
namespace AxiomADBatch.L4Wave1
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
open AxiomADResearch
open Aeneas Aeneas.Std Result native_guards
open NativeBinary64Cells NativeBinary64Rounding NativeRoundedArithmeticProof NativeWideRoundedProof
open NativeRoundedEndpointProof NativeRoundedAddSub NativeRoundedMul NativeRoundedDiv NativeRoundedFmaSqrt
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse

theorem nearest_unique (x : ℝ) (k l : Nat)
    (hk : nearestExtended x k) (hl : nearestExtended x l) : k = l := by
  have ordered : ∀ a b : Nat, a < b → nearestExtended x a → nearestExtended x b → False := by
    intro a b hab ha hb
    have hAB : (indexMagnitude a : ℝ) < (indexMagnitude b : ℝ) := by exact_mod_cast index_strictMono hab
    have h₁ := (ha.2.2 b hb.2.1).1
    have h₂ := (hb.2.2 a ha.2.1).1
    have he : |x - (indexMagnitude a : ℝ)| = |x - (indexMagnitude b : ℝ)| := le_antisymm h₁ h₂
    have hevenA : a % 2 = 0 := by
      by_contra hn
      exact (ne_of_lt ((ha.2.2 b hb.2.1).2 (ne_of_gt hab) hn)) he
    have hevenB : b % 2 = 0 := by
      by_contra hn
      exact (ne_of_lt ((hb.2.2 a ha.2.1).2 (ne_of_lt hab) hn)) he.symm
    have hmid : a+1 < b := by omega
    have hm₁ : (indexMagnitude a : ℝ) < (indexMagnitude (a+1) : ℝ) := by exact_mod_cast index_strictMono (show a < a+1 by omega)
    have hm₂ : (indexMagnitude (a+1) : ℝ) < (indexMagnitude b : ℝ) := by exact_mod_cast index_strictMono hmid
    have hs : (x - (indexMagnitude a : ℝ))^2 = (x - (indexMagnitude b : ℝ))^2 := by
      rw [← sq_abs (x - (indexMagnitude a : ℝ)), ← sq_abs (x - (indexMagnitude b : ℝ)), he]
    have hfactor : ((indexMagnitude b : ℝ)-(indexMagnitude a : ℝ)) * (2*x-(indexMagnitude a : ℝ)-(indexMagnitude b : ℝ)) = 0 := by nlinarith only [hs]
    have hx : 2*x = (indexMagnitude a : ℝ)+(indexMagnitude b : ℝ) := by
      rcases mul_eq_zero.mp hfactor with h | h
      · linarith
      · linarith
    have hxa : 0 ≤ x - (indexMagnitude a : ℝ) := by linarith
    have hcloser : |x - (indexMagnitude (a+1) : ℝ)| < |x - (indexMagnitude a : ℝ)| := by
      rw [abs_of_nonneg hxa, abs_lt]
      constructor <;> linarith
    have hj : a+1 ≤ infinityIndex := le_trans (Nat.le_of_lt hmid) hb.2.1
    exact (not_lt_of_ge ((ha.2.2 (a+1) hj).1)) hcloser
  rcases lt_trichotomy k l with h | h | h
  · exact False.elim (ordered k l h hk hl)
  · exact h
  · exact False.elim (ordered l k h hl hk)

end AxiomADBatch.L4Wave1
