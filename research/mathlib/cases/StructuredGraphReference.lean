module
public import NativeGraphJets
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace AxiomADResearch.StructuredGraphReference
open NativeGraphJets NativeUnaryAdmission RationalQuadrature
set_option maxHeartbeats 1500000
open scoped BigOperators

/-- Finite structured operators, scalarized without changing multiplicities.
    Coefficients may be active expressions. This is not a verified wire parser. -/
def sumExpr : List (Expr n) → Expr n
  | [] => .const 0
  | a::as => .add a (sumExpr as)

def gather (ix : Fin k → Fin m) (x : Fin m → Expr n) (i : Fin k) : Expr n := x (ix i)

def scatter (ix : Fin k → Fin m) (x : Fin k → Expr n) (j : Fin m) : Expr n :=
  sumExpr ((List.finRange k).map (fun i => if ix i = j then x i else .const 0))

def linear (a : Fin m → Fin k → Expr n) (x : Fin k → Expr n) (j : Fin m) : Expr n :=
  sumExpr ((List.finRange k).map (fun i => .mul (a j i) (x i)))

theorem sum_value (x : Fin n → ℝ) (es : List (Expr n)) :
    value x (sumExpr es) = (es.map (value x)).sum := by
  induction es with
  | nil => simp [sumExpr,value]
  | cons a as ih => simp [sumExpr,value,ih]

theorem sum_tangent (x dx : Fin n → ℝ) (es : List (Expr n)) :
    tangent x dx (sumExpr es) = (es.map (tangent x dx)).sum := by
  induction es with
  | nil => rfl
  | cons a as ih => simp [sumExpr,tangent,ih]

theorem sum_mixed (x dx u du : Fin n → ℝ) (es : List (Expr n)) :
    mixed x dx u du (sumExpr es) = (es.map (mixed x dx u du)).sum := by
  induction es with
  | nil => rfl
  | cons a as ih => simp [sumExpr,mixed,ih]

theorem gather_value (x : Fin n → ℝ) (ix : Fin k → Fin m) (a : Fin m → Expr n) (i : Fin k) :
    value x (gather ix a i) = value x (a (ix i)) := rfl

theorem scatter_value (x : Fin n → ℝ) (ix : Fin k → Fin m) (a : Fin k → Expr n) (j : Fin m) :
    value x (scatter ix a j) = ((List.finRange k).map (fun i => if ix i = j then value x (a i) else 0)).sum := by
  rw [scatter,sum_value,List.map_map]
  simp only [Function.comp_def]
  congr 1
  congr 1
  funext i
  split <;> simp [value]

theorem scatter_tangent (x dx : Fin n → ℝ) (ix : Fin k → Fin m) (a : Fin k → Expr n) (j : Fin m) :
    tangent x dx (scatter ix a j) = ((List.finRange k).map (fun i => if ix i = j then tangent x dx (a i) else 0)).sum := by
  rw [scatter,sum_tangent,List.map_map]
  simp only [Function.comp_def]
  congr 1
  congr 1
  funext i
  split <;> simp [tangent]

theorem linear_value (x : Fin n → ℝ) (a : Fin m → Fin k → Expr n) (b : Fin k → Expr n) (j : Fin m) :
    value x (linear a b j) = ((List.finRange k).map (fun i => value x (a j i) * value x (b i))).sum := by
  rw [linear,sum_value,List.map_map]
  simp only [Function.comp_def,value]

theorem linear_tangent (x dx : Fin n → ℝ) (a : Fin m → Fin k → Expr n) (b : Fin k → Expr n) (j : Fin m) :
    tangent x dx (linear a b j) = ((List.finRange k).map (fun i =>
      tangent x dx (a j i)*value x (b i)+value x (a j i)*tangent x dx (b i))).sum := by
  rw [linear,sum_tangent,List.map_map]
  simp only [Function.comp_def,tangent]

/-- Exact triangular row substitution and differentiated residual. Earlier
    solved rows are supplied as a finite list, with active coefficients. -/
def solveRow (diag rhs : Expr n) (terms : List (Expr n)) : Expr n :=
  .mul (.add rhs (.unary .neg (sumExpr terms))) (.unary .inv diag)

theorem solve_row_residual (x : Fin n → ℝ) (d b : Expr n) (ts : List (Expr n))
    (hd : value x d ≠ 0) :
    value x d * value x (solveRow d b ts) + value x (sumExpr ts) = value x b := by
  simp only [solveRow,value,NativeUnaryReference.denote]
  field_simp [hd]
  ring

theorem solve_row_tangent (x dx : Fin n → ℝ) (d b : Expr n) (ts : List (Expr n))
    (hd : value x d ≠ 0) :
    tangent x dx d * value x (solveRow d b ts) + value x d * tangent x dx (solveRow d b ts) +
      tangent x dx (sumExpr ts) = tangent x dx b := by
  simp only [solveRow,value,tangent,NativeUnaryReference.denote,NativeUnaryReference.slope]
  field_simp [hd]
  ring

/-- A scalarization of a weighted vector output, including seed variables.
    The coordinate probe has zero seed components, but the base direction may
    contain a changing reverse seed. -/
def weighted (outs : List (Expr n × Expr n)) : Expr n := sumExpr (outs.map fun (a,b) => .mul a b)

theorem weighted_value (x : Fin n → ℝ) (outs : List (Expr n × Expr n)) :
    value x (weighted outs) = (outs.map fun (a,b) => value x a * value x b).sum := by
  rw [weighted,sum_value,List.map_map]
  rfl

def checkValue (e : Expr n) (x dx : Fin n → ℚ) (p y j : Nat) (atol rtol : ℚ) : Bool :=
  match eval (boxes x dx (fun _ => 0) (fun _ => 0)) p e, decodeWord y, decodeWord j with
  | some b,some v,some d => within b.value v atol rtol && within b.jvp d atol rtol
  | _,_,_ => false

theorem check_value_sound (e : Expr n) (x dx : Fin n → ℚ) (p y j : Nat) (atol rtol : ℚ)
    (h : checkValue e x dx p y j atol rtol = true) :
    ∃ v d, decodeWord y = some v ∧ decodeWord j = some d ∧ Valid (fun i => (x i:ℝ)) e ∧
      |(v:ℝ)-value (fun i => (x i:ℝ)) e| ≤ (atol:ℝ)+(rtol:ℝ)*|value (fun i => (x i:ℝ)) e| ∧
      |(d:ℝ)-tangent (fun i => (x i:ℝ)) (fun i => (dx i:ℝ)) e| ≤
        (atol:ℝ)+(rtol:ℝ)*|tangent (fun i => (x i:ℝ)) (fun i => (dx i:ℝ)) e| := by
  unfold checkValue at h
  split at h
  next b v d hb hv hd =>
    obtain ⟨hg,he⟩ := eval_sound e _ (fun i => (x i:ℝ)) (fun i => (dx i:ℝ))
      (fun _ => (0:ℚ): Fin n → ℝ) (fun _ => (0:ℚ): Fin n → ℝ) p b
      (fun i => ⟨point_sound _,point_sound _,point_sound _,point_sound _⟩) hb
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨v,d,hv,hd,hg,within_sound _ _ _ _ _ he.1 h1,within_sound _ _ _ _ _ he.2.1 h2⟩
  next _ => contradiction

def checkPull (e : Expr n) (x dx u : Fin n → ℚ) (p g h : Nat) (atol rtol : ℚ) : Bool :=
  match eval (boxes x dx u (fun _ => 0)) p e, decodeWord g, decodeWord h with
  | some b,some a,some c => within b.gradient a atol rtol && within b.hvp c atol rtol
  | _,_,_ => false

theorem check_pull_sound (e : Expr n) (x dx u : Fin n → ℚ) (p g h : Nat) (atol rtol : ℚ)
    (ok : checkPull e x dx u p g h atol rtol = true) :
    ∃ a c, decodeWord g = some a ∧ decodeWord h = some c ∧ Valid (fun i => (x i:ℝ)) e ∧
      |(a:ℝ)-tangent (fun i => (x i:ℝ)) (fun i => (u i:ℝ)) e| ≤
        (atol:ℝ)+(rtol:ℝ)*|tangent (fun i => (x i:ℝ)) (fun i => (u i:ℝ)) e| ∧
      |(c:ℝ)-mixed (fun i => (x i:ℝ)) (fun i => (dx i:ℝ)) (fun i => (u i:ℝ)) (fun _ => ((0:ℚ):ℝ)) e| ≤
        (atol:ℝ)+(rtol:ℝ)*|mixed (fun i => (x i:ℝ)) (fun i => (dx i:ℝ)) (fun i => (u i:ℝ)) (fun _ => ((0:ℚ):ℝ)) e| := by
  unfold checkPull at ok
  split at ok
  next b a c hb ha hc =>
    obtain ⟨hg,he⟩ := eval_sound e _ (fun i => (x i:ℝ)) (fun i => (dx i:ℝ))
      (fun i => (u i:ℝ)) (fun _ => ((0:ℚ):ℝ)) p b
      (fun i => ⟨point_sound _,point_sound _,point_sound _,point_sound _⟩) hb
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨a,c,ha,hc,hg,within_sound _ _ _ _ _ he.2.2.1 h1,within_sound _ _ _ _ _ he.2.2.2 h2⟩
  next _ => contradiction

end AxiomADResearch.StructuredGraphReference
