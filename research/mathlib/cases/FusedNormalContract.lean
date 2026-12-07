-- Exact-real contracts for the explicit fused normal research kernel.
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace AxiomADResearch.FusedNormalContract
open scoped BigOperators

noncomputable def lane (y m s k c : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ((y - m) / s)^2 - k * Real.log s - c

-- Exact directional derivative of a single normal log-density contribution.
-- k=1 retains the scale term; k=0 omits it under a proven target mask.
theorem lane_jvp (y m s : ℝ → ℝ) (dy dm ds k c x : ℝ)
    (hy : HasDerivAt y dy x) (hm : HasDerivAt m dm x)
    (hs : HasDerivAt s ds x) (hp : 0 < s x) :
    HasDerivAt (fun t => lane (y t) (m t) (s t) k c)
      (-(y x - m x) / (s x)^2 * dy +
        (y x - m x) / (s x)^2 * dm +
        (((y x - m x) / s x)^2 - k) / s x * ds) x := by
  have hn := ne_of_gt hp
  have hz := (hy.sub hm).div hs hn
  have h := (((hz.pow 2).const_mul (-(1 / 2 : ℝ))).sub
    ((hs.log hn).const_mul k)).sub_const c
  unfold lane
  apply h.congr_deriv
  simp only [Pi.div_apply, Pi.sub_apply, Nat.reduceSub, pow_one]
  field_simp [hn]
  ring

-- Differentiation commutes with the finite reduction, for arbitrary lanes
-- (including repeated/broadcast argument functions).
theorem reduction_jvp {n : Nat} (y m s : Fin n → ℝ → ℝ)
    (dy dm ds : Fin n → ℝ) (k c x : ℝ)
    (hy : ∀ i, HasDerivAt (y i) (dy i) x)
    (hm : ∀ i, HasDerivAt (m i) (dm i) x)
    (hs : ∀ i, HasDerivAt (s i) (ds i) x)
    (hp : ∀ i, 0 < s i x) :
    HasDerivAt (fun t => ∑ i, lane (y i t) (m i t) (s i t) k c)
      (∑ i, (-(y i x - m i x) / (s i x)^2 * dy i +
        (y i x - m i x) / (s i x)^2 * dm i +
        (((y i x - m i x) / s i x)^2 - k) / s i x * ds i)) x := by
  apply HasDerivAt.fun_sum
  intro i _
  exact lane_jvp (y i) (m i) (s i) (dy i) (dm i) (ds i) k c x
    (hy i) (hm i) (hs i) (hp i)

-- Common scale: one division and one subtraction after the sum of squares.
-- Holds in exact arithmetic, not as a claim about f64 reassociation.
theorem shared_scale_score {n : Nat} (z : Fin n → ℝ) (k s : ℝ) :
    (∑ i, ((z i)^2 - k) / s) = ((∑ i, (z i)^2) - (n : ℝ) * k) / s := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
  simp

-- Shards can be regrouped in the exact real semantics. IEEE reassociation
-- requires a separate numerical contract, not just this equality.
theorem shard_add {I : Type} [DecidableEq I] (a b : Finset I)
    (h : Disjoint a b) (f : I → ℝ) :
    (∑ i ∈ a ∪ b, f i) = (∑ i ∈ a, f i) + (∑ i ∈ b, f i) := by
  exact Finset.sum_union h

end AxiomADResearch.FusedNormalContract
