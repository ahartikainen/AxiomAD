import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace AxiomADResearch.NativeIntervalGate

/-- Error radius for a reported value relative to both enclosure endpoints,
matching the independent Python gate. -/
noncomputable def radius (lo hi reported : ℝ) : ℝ := max |reported-lo| |reported-hi|

theorem radius_sound (lo hi exact reported : ℝ) (hl : lo ≤ exact) (hu : exact ≤ hi) :
    |reported-exact| ≤ radius lo hi reported := by
  have ha := le_max_left |reported-lo| |reported-hi|
  have hb := le_max_right |reported-lo| |reported-hi|
  have hc := le_abs_self (reported-lo)
  have hd := neg_le_abs (reported-hi)
  apply abs_le.mpr
  constructor <;> unfold radius at * <;> linarith

theorem gate_sound (lo hi exact reported tolerance : ℝ) (hl : lo ≤ exact) (hu : exact ≤ hi)
    (accept : radius lo hi reported ≤ tolerance) : |reported-exact| ≤ tolerance :=
  (radius_sound lo hi exact reported hl hu).trans accept

/-- All six reported vectors can share a single absolute tolerance; shape
agreement and enclosure containment are required before applying this theorem. -/
theorem vector_gate {ι : Type} (lo hi exact reported : ι → ℝ) (tolerance : ℝ)
    (contains : ∀ i, lo i ≤ exact i ∧ exact i ≤ hi i)
    (accept : ∀ i, radius (lo i) (hi i) (reported i) ≤ tolerance) :
    ∀ i, |reported i-exact i| ≤ tolerance :=
  fun i => gate_sound _ _ _ _ _ (contains i).1 (contains i).2 (accept i)

end AxiomADResearch.NativeIntervalGate
