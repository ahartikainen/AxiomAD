import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

namespace AxiomADResearch.ChainPlanner

variable {K : Type} [Field K] {m k l n : Nat}

inductive Order where
  | left | right
  deriving DecidableEq, BEq, Repr

/-- Classical dense multiplication count; excludes addition, memory and
backend-specific effects. The final matrix is required in this experiment. -/
def cost (m k l n : Nat) : Order → Nat
  | .left => m*k*l + m*l*n
  | .right => k*l*n + m*k*n

def choose (m k l n : Nat) : Order :=
  if cost m k l n .left ≤ cost m k l n .right then .left else .right

theorem choose_min (m k l n : Nat) (o : Order) :
    cost m k l n (choose m k l n) ≤ cost m k l n o := by
  unfold choose
  split <;> cases o <;> simp_all
  omega

def product (o : Order) (A : Matrix (Fin m) (Fin k) K) (B : Matrix (Fin k) (Fin l) K)
    (C : Matrix (Fin l) (Fin n) K) : Matrix (Fin m) (Fin n) K :=
  match o with
  | .left => (A*B)*C
  | .right => A*(B*C)

theorem product_sound (o : Order) (A : Matrix (Fin m) (Fin k) K) (B : Matrix (Fin k) (Fin l) K)
    (C : Matrix (Fin l) (Fin n) K) : product o A B C = A*(B*C) := by
  cases o <;> simp [product, Matrix.mul_assoc]

/-- If only a vector action is required, never require materialization of
intermediate matrix products. This specifies a different output contract. -/
theorem nested_action (o : Order) (A : Matrix (Fin m) (Fin k) K) (B : Matrix (Fin k) (Fin l) K)
    (C : Matrix (Fin l) (Fin n) K) (x : Fin n → K) :
    (product o A B C).mulVec x = A.mulVec (B.mulVec (C.mulVec x)) := by
  rw [product_sound]
  simp only [Matrix.mulVec_mulVec]

#eval do
  unless choose 100 2 100 2 == Order.right do throw (IO.userError "right cost")
  unless choose 2 100 2 100 == Order.left do throw (IO.userError "left cost")
  unless choose 3 3 3 3 == Order.left do throw (IO.userError "tie policy")
  IO.println "PASS dense chain planner fixtures"

end AxiomADResearch.ChainPlanner
