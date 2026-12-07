import FusedNormalAD

namespace AxiomADResearch.FusedNormalSchedule
open scoped BigOperators
open FusedNormalAD (Broadcast accumulate accumulate_correct target score pullback)
open FusedNormalContract (lane shared_scale_score)

/-- Checked scalar/vector argument width, for a known lane count. -/
def validWidth (n m : Nat) : Bool := 0 < n && (m == 1 || m == n)

def decodeWidth (n m : Nat) : Option (Broadcast n m) :=
  if 0 < n then
    if h : m = 1 then some (h.symm ▸ Broadcast.scalar)
    else if h : m = n then some (h.symm ▸ Broadcast.vector) else none
  else none

theorem decode_width_iff (n m : Nat) :
    (decodeWidth n m).isSome = validWidth n m := by
  by_cases hn : 0 < n <;> by_cases h1 : m = 1 <;> by_cases hm : m = n <;>
    simp_all [decodeWidth, validWidth]

theorem decode_width_bound (n m : Nat) (b : Broadcast n m)
    (i : Fin n) :
    (b.index i).val = (if m = 1 then 0 else i.val) := by
  cases b with
  | scalar => simp [Broadcast.index]
  | vector =>
    by_cases hn : n = 1
    · subst n
      simp [Broadcast.index]
    · simp [Broadcast.index, hn]

/-- Same left fold used for the residual squares and log-scale contributions.
    Equality to a finite sum is exact, not a floating-point order claim. -/
def sumLoop {K : Type} [AddCommMonoid K] (xs : List K) (init : K) : K :=
  xs.foldl (· + ·) init

theorem sum_loop_correct {K : Type} [AddCommMonoid K] (xs : List K) (init : K) :
    sumLoop xs init = init + xs.sum := by
  induction xs generalizing init with
  | nil => simp [sumLoop]
  | cons a xs ih =>
    simp only [sumLoop, List.foldl_cons, List.sum_cons]
    rw [show List.foldl (·+·) (init+a) xs = (init+a)+xs.sum from ih _]
    rw [add_assoc]

theorem reduce_correct {K : Type} [AddCommMonoid K] (f : Fin n → K) :
    sumLoop ((List.finRange n).map f) 0 = ∑ i, f i := by
  rw [sum_loop_correct, zero_add, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

/-- Exact counterpart of Rust's normalized residual loop and final target
    reduction. Real.log represents the ideal log, not the native library. -/
noncomputable def fusedValue (y m s : Fin n → ℝ) (k c : ℝ) : ℝ :=
  -(1/2 : ℝ) * sumLoop ((List.finRange n).map fun i => ((y i-m i)/s i)^2) 0 -
  k * sumLoop ((List.finRange n).map fun i => Real.log (s i)) 0 - (n : ℝ)*c

theorem fused_value_correct (y m s : Fin n → ℝ) (k c : ℝ) :
    fusedValue y m s k c = ∑ i, lane (y i) (m i) (s i) k c := by
  simp only [fusedValue, reduce_correct, lane, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

noncomputable def sharedValue (y m : Fin n → ℝ) (s k c : ℝ) : ℝ :=
  -(1/2 : ℝ) * sumLoop ((List.finRange n).map fun i => ((y i-m i)*s⁻¹)^2) 0 -
  k * ((n : ℝ)*Real.log s) - (n : ℝ)*c

theorem shared_value_correct (y m : Fin n → ℝ) (s k c : ℝ) :
    sharedValue y m s k c = fusedValue y m (fun _ => s) k c := by
  simp only [sharedValue, fusedValue, reduce_correct, div_eq_mul_inv]
  simp

theorem fused_broadcast_target (by_ : Broadcast n ny) (bm : Broadcast n nm) (bs : Broadcast n ns)
    (y : Fin ny → ℝ) (m : Fin nm → ℝ) (s : Fin ns → ℝ) (k c : ℝ) :
    fusedValue (fun i => y (by_.index i)) (fun i => m (bm.index i)) (fun i => s (bs.index i)) k c =
      target by_ bm bs y m s k c := fused_value_correct _ _ _ _ _

/-- The shared scale special case avoids one score division per observation. -/
theorem shared_gradient_correct (by_ : Broadcast n ny) (bm : Broadcast n nm)
    (y : Fin ny → ℝ) (m : Fin nm → ℝ) (s k : ℝ) (j : Fin 1) :
    (pullback by_ bm Broadcast.scalar y m (fun _ => s) k 1).2.2 j =
      (sumLoop ((List.finRange n).map fun i => ((y (by_.index i)-m (bm.index i))*s⁻¹)^2) 0 -
        (n : ℝ)*k)/s := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  simp only [pullback, score, accumulate_correct, IndexedOperators.scatter, Broadcast.index,
    ite_true, one_mul, reduce_correct, ← div_eq_mul_inv]
  exact shared_scale_score _ _ _

/-- A fixed sigma term may be omitted only if independent of the parameters.
    This establishes the normal-specific target offset (normalizer included). -/
theorem fixed_scale_mask (y m : Fin n → ℝ) (s : Fin n → ℝ) (k c : ℝ) :
    fusedValue y m s 1 c = fusedValue y m s k 0 -
      (1-k) * (∑ i, Real.log (s i)) - (n : ℝ)*c := by
  simp only [fusedValue, reduce_correct]
  ring

/-- The same fixed-scale offset preserves the derivative for every parameter
    curve, including when observations themselves depend on the parameters. -/
theorem fixed_scale_derivative (y m : Fin n → ℝ → ℝ) (s : Fin n → ℝ) (k c : ℝ) :
    deriv (fun t => fusedValue (fun i => y i t) (fun i => m i t) s 1 c) =
      deriv (fun t => fusedValue (fun i => y i t) (fun i => m i t) s k 0) := by
  funext t
  have he : (fun t => fusedValue (fun i => y i t) (fun i => m i t) s 1 c) =
      fun t => fusedValue (fun i => y i t) (fun i => m i t) s k 0 -
        (1-k) * (∑ i, Real.log (s i)) - (n : ℝ)*c := by
    funext x
    exact fixed_scale_mask _ _ _ _ _
  rw [he]
  simp only [deriv_sub_const]

end AxiomADResearch.FusedNormalSchedule
