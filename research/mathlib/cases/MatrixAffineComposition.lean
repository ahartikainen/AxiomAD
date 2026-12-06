import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace AxiomADResearch.MatrixAffine

variable {K : Type} [Field K] {m n k l : Nat}

/-- Affine maps with a type-safe state dimension at each end. -/
structure Affine (K : Type) (m n : Nat) where
  linear : Matrix (Fin m) (Fin n) K
  offset : Fin m → K

def run (a : Affine K m n) (x : Fin n → K) : Fin m → K := a.linear.mulVec x + a.offset

def compose (a : Affine K m k) (b : Affine K k n) : Affine K m n :=
  ⟨a.linear*b.linear, a.linear.mulVec b.offset + a.offset⟩

theorem compose_sound (a : Affine K m k) (b : Affine K k n) (x : Fin n → K) :
    run (compose a b) x = run a (run b x) := by
  simp only [run, compose, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  abel

theorem compose_assoc (a : Affine K m k) (b : Affine K k l) (c : Affine K l n) :
    compose (compose a b) c = compose a (compose b c) := by
  simp only [compose, Matrix.mul_assoc, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  congr 1
  abel

def identity (n : Nat) : Affine K n n := ⟨1,0⟩

theorem identity_run (x : Fin n → K) : run (identity n) x = x := by simp [run, identity]

/-- The state Jacobian is independent of the offsets. Its reverse action
reverses the order of the linear components. -/
theorem compose_reverse (a : Affine K m k) (b : Affine K k n) (w : Fin m → K) :
    (compose a b).linear.transpose.mulVec w = b.linear.transpose.mulVec (a.linear.transpose.mulVec w) := by
  simp [compose, Matrix.transpose_mul]

/-- Parallel prefix schedules can use any binary parenthesization of these
compositions. This verifies the actual two-stage composed affine action. -/
theorem three_stage (a : Affine K m k) (b : Affine K k l) (c : Affine K l n) (x : Fin n → K) :
    run (compose (compose a b) c) x = run a (run b (run c x)) := by
  rw [compose_sound, compose_sound]

#eval do
  let a : Affine ℚ 2 2 := ⟨fun i j => if i = j then 2 else 0, fun _ => 1⟩
  let b : Affine ℚ 2 2 := ⟨fun i j => if i = j then 3 else 0, fun _ => 2⟩
  unless run (compose a b) (fun _ => 5) 1 == 35 do throw (IO.userError "affine composition")
  IO.println "PASS affine composition fixture"

end AxiomADResearch.MatrixAffine
