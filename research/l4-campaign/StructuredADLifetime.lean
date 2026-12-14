import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace AxiomAD.L4Campaign.StructuredADLifetime
open scoped BigOperators
set_option autoImplicit false
variable {R : Type} [CommRing R]

abbrev Mat (R : Type) (r c : Nat) := Fin r → Fin c → R

def mul {r k c : Nat} (a : Mat R r k) (b : Mat R k c) (i : Fin r) (j : Fin c) : R :=
  ∑ l : Fin k, a i l * b l j

def shift {r c : Nat} (a da : Mat R r c) (t : R) : Mat R r c :=
  fun i j => a i j + t * da i j

def leftPullback {r k c : Nat} (w : Mat R r c) (b : Mat R k c) (i : Fin r) (l : Fin k) : R :=
  ∑ j : Fin c, w i j * b l j

def rightPullback {r k c : Nat} (w : Mat R r c) (a : Mat R r k) (l : Fin k) (j : Fin c) : R :=
  ∑ i : Fin r, w i j * a i l

theorem matmul_shift {r k c : Nat} (a da : Mat R r k) (b db : Mat R k c)
    (t : R) (i : Fin r) (j : Fin c) :
    mul (shift a da t) (shift b db t) i j =
      mul a b i j + t * (mul da b i j + mul a db i j) + t * t * mul da db i j := by
  simp only [mul, shift, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem left_shift {r k c : Nat} (w dw : Mat R r c) (b db : Mat R k c)
    (t : R) (i : Fin r) (l : Fin k) :
    leftPullback (shift w dw t) (shift b db t) i l =
      leftPullback w b i l + t * (leftPullback dw b i l + leftPullback w db i l) +
        t * t * leftPullback dw db i l := by
  simp only [leftPullback, shift, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem right_shift {r k c : Nat} (w dw : Mat R r c) (a da : Mat R r k)
    (t : R) (l : Fin k) (j : Fin c) :
    rightPullback (shift w dw t) (shift a da t) l j =
      rightPullback w a l j + t * (rightPullback dw a l j + rightPullback w da l j) +
        t * t * rightPullback dw da l j := by
  simp only [rightPullback, shift, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem left_pairing {r k c : Nat} (w : Mat R r c) (da : Mat R r k) (b : Mat R k c) :
    (∑ i : Fin r, ∑ j : Fin c, w i j * mul da b i j) =
    ∑ i : Fin r, ∑ l : Fin k, leftPullback w b i l * da i l := by
  simp only [mul, leftPullback, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem right_pairing {r k c : Nat} (w : Mat R r c) (a : Mat R r k) (db : Mat R k c) :
    (∑ i : Fin r, ∑ j : Fin c, w i j * mul a db i j) =
    ∑ l : Fin k, ∑ j : Fin c, rightPullback w a l j * db l j := by
  simp only [mul, rightPullback, Finset.mul_sum, Finset.sum_mul]
  calc
    (∑ i : Fin r, ∑ j : Fin c, ∑ l : Fin k, w i j * (a i l * db l j)) =
        ∑ i : Fin r, ∑ l : Fin k, ∑ j : Fin c, w i j * (a i l * db l j) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
    _ = ∑ l : Fin k, ∑ i : Fin r, ∑ j : Fin c, w i j * (a i l * db l j) := Finset.sum_comm
    _ = ∑ l : Fin k, ∑ j : Fin c, ∑ i : Fin r, w i j * a i l * db l j := by
          apply Finset.sum_congr rfl
          intro l _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i _
          ring

def mask (active : Bool) (x : R) : R := if active then x else 0

theorem mask_linear (active : Bool) (x y t : R) :
    mask active (x + t * y) = mask active x + t * mask active y := by
  cases active <;> simp [mask]

theorem mask_pairing (active : Bool) (x y : R) : mask active x * y = x * mask active y := by
  cases active <;> simp [mask]

-- A serial tape stores forward events at indices 0..n-1 and reverses
-- at events n+1..2*n. These are mathematical lifetimes, not an allocator proof.
def reverseEvent (n i : Nat) : Nat := 2*n-i

theorem reverse_order (n i j : Nat) (h : i < j) (hj : j < n) :
    reverseEvent n j < reverseEvent n i := by
  unfold reverseEvent
  omega

theorem saved_operand_live (n operand node : Nat) (h : operand < node) (hn : node < n) :
    operand ≤ node ∧ node < reverseEvent n node ∧ reverseEvent n node < reverseEvent n operand := by
  unfold reverseEvent
  omega

theorem adjoint_contribution_live (n operand node : Nat) (h : operand < node) (hn : node < n) :
    n ≤ reverseEvent n node ∧ reverseEvent n node < reverseEvent n operand := by
  unfold reverseEvent
  omega

theorem reverse_event_unique (n i j : Nat) (hi : i < n) (hj : j < n)
    (h : reverseEvent n i = reverseEvent n j) : i = j := by
  unfold reverseEvent at h
  omega

theorem lifetime_reuse_safe (first last nextFirst event : Nat)
    (ordered : last < nextFirst) (live : first ≤ event ∧ event ≤ last) : event < nextFirst := by omega

theorem arena_disjoint (base len nextBase nextLen i j : Nat)
    (h : base + len ≤ nextBase) (hi : i < len) (hj : j < nextLen) :
    base+i < nextBase+j ∧ nextBase+j < nextBase+nextLen := by omega

end AxiomAD.L4Campaign.StructuredADLifetime
