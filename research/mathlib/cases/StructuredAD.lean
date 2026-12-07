import StructuredWire
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace AxiomADResearch.StructuredAD

open scoped BigOperators
variable {K : Type} [Field K] {o m n l : Nat}

/-- The active coefficients are shared across every batch and lane. Their
cotangents must therefore sum contributions over both of those dimensions. -/
def action (a : Fin m → Fin n → K) (x : Fin o → Fin n → Fin l → K) : Fin o → Fin m → Fin l → K :=
  fun b i k => ∑ j, a i j * x b j k

def jvp (a da : Fin m → Fin n → K) (x dx : Fin o → Fin n → Fin l → K) : Fin o → Fin m → Fin l → K :=
  fun b i k => ∑ j, (a i j * dx b j k + da i j * x b j k)

def inputPull (a : Fin m → Fin n → K) (w : Fin o → Fin m → Fin l → K) : Fin o → Fin n → Fin l → K :=
  fun b j k => ∑ i, w b i k * a i j

def coeffPull (x : Fin o → Fin n → Fin l → K) (w : Fin o → Fin m → Fin l → K) : Fin m → Fin n → K :=
  fun i j => ∑ b, ∑ k, w b i k * x b j k

/-- Exact transpose identity for a batched and strided matrix action, including
all independent coefficient directions. In a sparse operator, absent
coefficient directions are zero, and only stored entries need their pullback. -/
theorem axis_pair (a da : Fin m → Fin n → K) (x dx : Fin o → Fin n → Fin l → K)
    (w : Fin o → Fin m → Fin l → K) :
    (∑ b, ∑ i, ∑ k, w b i k * jvp a da x dx b i k) =
      (∑ b, ∑ j, ∑ k, inputPull a w b j k * dx b j k) +
      (∑ i, ∑ j, coeffPull x w i j * da i j) := by
  simp only [jvp,inputPull,coeffPull,Finset.mul_sum,mul_add,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro b _
    calc
      (∑ i, ∑ k, ∑ j, w b i k * (a i j * dx b j k)) =
          ∑ i, ∑ j, ∑ k, w b i k * (a i j * dx b j k) := by
        apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
      _ = ∑ j, ∑ i, ∑ k, w b i k * (a i j * dx b j k) := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, w b i k * (a i j * dx b j k) := by
        apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro i _; ring
  · calc
      (∑ b, ∑ i, ∑ k, ∑ j, w b i k * (da i j * x b j k)) =
          ∑ i, ∑ b, ∑ k, ∑ j, w b i k * (da i j * x b j k) := Finset.sum_comm
      _ = ∑ i, ∑ b, ∑ j, ∑ k, w b i k * (da i j * x b j k) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, ∑ b, ∑ k, w b i k * (da i j * x b j k) := by
        apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro k _; ring

/-- Exact model of the two-component native dual. -/
structure Dual (K : Type) where
  v : K
  d : K
  deriving Repr

def mul (a b : Dual K) : Dual K := ⟨a.v*b.v,a.d*b.v+a.v*b.d⟩
def add (a b : Dual K) : Dual K := ⟨a.v+b.v,a.d+b.d⟩
def sum (xs : List (Dual K)) : Dual K := xs.foldl add ⟨0,0⟩

private theorem fold_v (xs : List (Dual K)) (a : Dual K) :
    (xs.foldl add a).v = a.v + (xs.map Dual.v).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,add,List.map_cons,List.sum_cons]; ring
private theorem fold_d (xs : List (Dual K)) (a : Dual K) :
    (xs.foldl add a).d = a.d + (xs.map Dual.d).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,add,List.map_cons,List.sum_cons]; ring

theorem sum_value (xs : List (Dual K)) : (sum xs).v = (xs.map Dual.v).sum := by
  simp [sum,fold_v]
theorem sum_tangent (xs : List (Dual K)) : (sum xs).d = (xs.map Dual.d).sum := by
  simp [sum,fold_d]

private theorem fin_sum {s : Nat} (f : Fin s → K) :
    ((List.finRange s).map f).sum = ∑ j, f j := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

/-- The row loop accumulates dual products in the same order as the native
primitive; its exact primal and tangent projections are proved separately. -/
def dualAction (a : Fin m → Fin n → Dual K) (x : Fin o → Fin n → Fin l → Dual K)
    (b : Fin o) (i : Fin m) (k : Fin l) : Dual K :=
  sum ((List.finRange n).map fun j => mul (a i j) (x b j k))

def dualInputPull (a : Fin m → Fin n → Dual K) (w : Fin o → Fin m → Fin l → Dual K)
    (b : Fin o) (j : Fin n) (k : Fin l) : Dual K :=
  sum ((List.finRange m).map fun i => mul (w b i k) (a i j))

def dualCoeffPull (x : Fin o → Fin n → Fin l → Dual K) (w : Fin o → Fin m → Fin l → Dual K)
    (i : Fin m) (j : Fin n) : Dual K :=
  sum ((List.finRange o).map fun b => sum ((List.finRange l).map fun k => mul (w b i k) (x b j k)))

theorem dual_action_value (a : Fin m → Fin n → Dual K) (x : Fin o → Fin n → Fin l → Dual K)
    (b : Fin o) (i : Fin m) (k : Fin l) : (dualAction a x b i k).v =
      action (fun i j => (a i j).v) (fun b j k => (x b j k).v) b i k := by
  simp only [dualAction,sum_value,List.map_map,Function.comp_def,mul,action,fin_sum]

theorem dual_action_tangent (a : Fin m → Fin n → Dual K) (x : Fin o → Fin n → Fin l → Dual K)
    (b : Fin o) (i : Fin m) (k : Fin l) : (dualAction a x b i k).d =
      jvp (fun i j => (a i j).v) (fun i j => (a i j).d)
        (fun b j k => (x b j k).v) (fun b j k => (x b j k).d) b i k := by
  simp only [dualAction,sum_tangent,List.map_map,Function.comp_def,mul,jvp,fin_sum]
  apply Finset.sum_congr rfl; intro j _; ring

theorem dual_input_value (a : Fin m → Fin n → Dual K) (w : Fin o → Fin m → Fin l → Dual K)
    (b : Fin o) (j : Fin n) (k : Fin l) : (dualInputPull a w b j k).v =
      inputPull (fun i j => (a i j).v) (fun b i k => (w b i k).v) b j k := by
  simp only [dualInputPull,sum_value,List.map_map,Function.comp_def,mul,inputPull,fin_sum]

theorem dual_coeff_value (x : Fin o → Fin n → Fin l → Dual K) (w : Fin o → Fin m → Fin l → Dual K)
    (i : Fin m) (j : Fin n) : (dualCoeffPull x w i j).v =
      coeffPull (fun b j k => (x b j k).v) (fun b i k => (w b i k).v) i j := by
  simp only [dualCoeffPull,sum_value,List.map_map,Function.comp_def,mul,coeffPull,fin_sum]

/-- The native mixed-mode input pullback is the derivative of the mathematical
input cotangent, including a varying output seed. -/
theorem dual_input_derivative (a : Real → Fin m → Fin n → Dual Real)
    (w : Real → Fin o → Fin m → Fin l → Dual Real) (t : Real)
    (ha : ∀ i j, HasDerivAt (fun s => (a s i j).v) (a t i j).d t)
    (hw : ∀ b i k, HasDerivAt (fun s => (w s b i k).v) (w t b i k).d t)
    (b : Fin o) (j : Fin n) (k : Fin l) :
    HasDerivAt (fun s => inputPull (fun i j => (a s i j).v) (fun b i k => (w s b i k).v) b j k)
      (dualInputPull (a t) (w t) b j k).d t := by
  simp only [inputPull,dualInputPull,sum_tangent,List.map_map,Function.comp_def,mul,fin_sum]
  exact HasDerivAt.fun_sum (fun i _ => (hw b i k).mul (ha i j))

/-- Shared coefficients collect contributions from every batch and lane;
the differentiated pullback uses the same accumulation, not a dense Hessian. -/
theorem dual_coeff_derivative (x : Real → Fin o → Fin n → Fin l → Dual Real)
    (w : Real → Fin o → Fin m → Fin l → Dual Real) (t : Real)
    (hx : ∀ b j k, HasDerivAt (fun s => (x s b j k).v) (x t b j k).d t)
    (hw : ∀ b i k, HasDerivAt (fun s => (w s b i k).v) (w t b i k).d t)
    (i : Fin m) (j : Fin n) :
    HasDerivAt (fun s => coeffPull (fun b j k => (x s b j k).v) (fun b i k => (w s b i k).v) i j)
      (dualCoeffPull (x t) (w t) i j).d t := by
  simp only [coeffPull,dualCoeffPull,sum_tangent,List.map_map,Function.comp_def,mul,fin_sum]
  exact HasDerivAt.fun_sum (fun b _ => HasDerivAt.fun_sum (fun k _ => (hw b i k).mul (hx b j k)))

theorem dual_action_derivative (a : Real → Fin m → Fin n → Dual Real)
    (x : Real → Fin o → Fin n → Fin l → Dual Real) (t : Real)
    (ha : ∀ i j, HasDerivAt (fun s => (a s i j).v) (a t i j).d t)
    (hx : ∀ b j k, HasDerivAt (fun s => (x s b j k).v) (x t b j k).d t)
    (b : Fin o) (i : Fin m) (k : Fin l) :
    HasDerivAt (fun s => action (fun i j => (a s i j).v) (fun b j k => (x s b j k).v) b i k)
      (dualAction (a t) (x t) b i k).d t := by
  simp only [action,dualAction,sum_tangent,List.map_map,Function.comp_def,mul,fin_sum]
  exact HasDerivAt.fun_sum (fun j _ => (ha i j).mul (hx b j k))

end AxiomADResearch.StructuredAD
