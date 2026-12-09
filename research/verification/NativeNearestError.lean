import NativeCertifiedRounding

namespace AxiomADResearch.NativeNearestError
open Aeneas Aeneas.Std Result native_guards NativeCertifiedWord NativeBinary64Dispatch NativeBinary64Rounding NativeBinary64OperationRounding

/-- The selected finite magnitude has an error of at most half its upper
    neighbor spacing, even at subnormal and binade boundaries. -/
theorem nearest_error (x : ℝ) (w : Nat) (h : nearestEven x w) :
    |x - (indexMagnitude w : ℝ)| ≤ (2:ℝ)^indexPower w / 2 := by
  obtain ⟨hx,hw,h⟩ := h
  have hp : (0:ℝ) < 2^indexPower w := by positivity
  by_cases hu : (indexMagnitude w : ℝ) ≤ x
  · have hs : (indexMagnitude (w+1) : ℝ) = (indexMagnitude w : ℝ) + (2:ℝ)^indexPower w := by
      exact_mod_cast index_succ w
    have hb := (h (w+1) (by omega)).1
    rw [hs] at hb
    rw [abs_of_nonneg (sub_nonneg.mpr hu)] at hb ⊢
    by_cases hz : (indexMagnitude w : ℝ) + (2:ℝ)^indexPower w ≤ x
    · rw [abs_of_nonneg (by linarith : 0 ≤ x - ((indexMagnitude w : ℝ) + (2:ℝ)^indexPower w))] at hb
      linarith
    · rw [abs_of_nonpos (by linarith : x - ((indexMagnitude w : ℝ) + (2:ℝ)^indexPower w) ≤ 0)] at hb
      linarith
  · have hpos : 0 < w := by
      by_contra hn
      have hw0 : w = 0 := by omega
      rw [hw0,index_zero] at hu
      exact hu (by simpa using hx)
    have hs : (indexMagnitude w : ℝ) = (indexMagnitude (w-1) : ℝ) + (2:ℝ)^indexPower (w-1) := by
      have hs := index_succ (w-1)
      rw [show w-1+1 = w by omega] at hs
      exact_mod_cast hs
    have hgap : (2:ℝ)^indexPower (w-1) ≤ (2:ℝ)^indexPower w := by
      apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      rw [predecessor_power w hpos]
      split <;> omega
    have hb := (h (w-1) (by omega)).1
    rw [abs_of_nonpos (by linarith : x - (indexMagnitude w : ℝ) ≤ 0)] at hb ⊢
    by_cases hz : (indexMagnitude (w-1) : ℝ) ≤ x
    · rw [abs_of_nonneg (sub_nonneg.mpr hz)] at hb
      linarith
    · rw [abs_of_nonpos (by linarith : x - (indexMagnitude (w-1) : ℝ) ≤ 0)] at hb
      have hgapPos : (0:ℝ) < 2^indexPower (w-1) := by positivity
      linarith

/-- Absolute error in actual real units, including half the smallest
    subnormal for zero and the lowest binade. -/
theorem nearest_real_error (x : ℝ) (w : Nat) (h : nearestEven x w) :
    |x / 2^1074 - (indexMagnitude w : ℝ) / 2^1074| ≤ (2:ℝ)^indexPower w / 2 / 2^1074 := by
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^1074)]
  exact div_le_div_of_nonneg_right (nearest_error x w h) (by positivity)

universe u

/-- A bound depending only on the returned word, rather than a global
    rounding oracle. This contract is suitable for a posteriori budgets. -/

theorem certified_step_error {P : Type u} (inst : WordCandidate P) (emit : P → U8 → U64 → U64 → U64 → U64)
    (h : ProviderTotal inst emit) (provider : P) (op : U8) (a b c : Option U64) :
    certified_step inst provider op a b c ⦃ r => r.provider = provider ∧ ∀ w, r.word = some w →
      ∃ x y z, a = some x ∧ b = some y ∧ c = some z ∧
        wordCertificate op.val x.val y.val z.val w.val ∧
        |exactMagnitude op.val x.val y.val z.val / 2^1074 - wordMagnitude w.val / 2^1074| ≤
          (2:ℝ)^indexPower (magnitudeIndex w.val) / 2 / 2^1074 ⦄ := by
  apply WP.spec_mono (AxiomADResearch.NativeCertifiedRounding.certified_step_nearest inst emit h provider op a b c)
  intro r hr
  refine ⟨hr.1,?_⟩
  intro w hw
  obtain ⟨x,y,z,hx,hy,hz,hc,hn⟩ := hr.2 w hw
  exact ⟨x,y,z,hx,hy,hz,hc,nearest_real_error _ _ hn⟩
end AxiomADResearch.NativeNearestError
