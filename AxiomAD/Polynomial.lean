import AxiomAD.Dual
import AxiomAD.Graph

/-! Sparse multivariate polynomial certificates. Sorted monomial keys and
coalesced nonzero integer coefficients form deterministic signatures for the
supported polynomial fragment. Equality is a sufficient certificate; no
completeness claim is needed for soundness. -/
namespace AxiomAD

abbrev Monomial := List Nat
abbrev Polynomial := List (Monomial × Int)

namespace Monomial
variable {R : Type} [Lean.Grind.CommRing R]

def eval (x : Env R) : Monomial → R
  | [] => 1
  | i :: is => x i * eval x is

def insert (i : Nat) : Monomial → Monomial
  | [] => [i]
  | j :: js => if i ≤ j then i :: j :: js else j :: insert i js

def mul (a b : Monomial) : Monomial := a.foldr insert b

theorem eval_insert (x : Env R) (i : Nat) (m : Monomial) :
    eval x (insert i m) = x i * eval x m := by
  induction m with
  | nil => rfl
  | cons j js ih =>
    simp only [insert]; split <;> simp [eval,ih] <;> grind

theorem eval_mul (x : Env R) (a b : Monomial) :
    eval x (mul a b) = eval x a * eval x b := by
  induction a with
  | nil => simp [mul,eval]; grind
  | cons i is ih =>
    change eval x (insert i (mul is b)) = _
    rw [eval_insert,ih]; simp [eval]; grind
end Monomial

namespace Polynomial
variable {R : Type} [Lean.Grind.CommRing R]
local instance : IntCast R := Lean.Grind.Ring.intCast

def eval (x : Env R) : Polynomial → R
  | [] => 0
  | (m,c) :: ps => Int.cast c * Monomial.eval x m + eval x ps

/-- Canonical insertion. Comparisons only affect layout, not semantics. -/
def insert (m : Monomial) (c : Int) : Polynomial → Polynomial
  | [] => if c = 0 then [] else [(m,c)]
  | (n,d) :: ps =>
    if c = 0 then (n,d) :: ps
    else if m = n then
      if c+d = 0 then ps else (n,c+d) :: ps
    else if compare m n = .lt then (m,c) :: (n,d) :: ps
    else (n,d) :: insert m c ps

def add (a b : Polynomial) : Polynomial := a.foldr (fun (m,c) p => insert m c p) b

def scaleMonomial (m : Monomial) (c : Int) : Polynomial → Polynomial
  | [] => []
  | (n,d) :: ps => insert (Monomial.mul m n) (c*d) (scaleMonomial m c ps)

def mul : Polynomial → Polynomial → Polynomial
  | [], _ => []
  | (m,c) :: ps, b => add (scaleMonomial m c b) (mul ps b)

def neg (p : Polynomial) : Polynomial := scaleMonomial [] (-1) p

def constant (c : Int) : Polynomial := insert [] c []
def input (i : Nat) : Polynomial := [([i],1)]

theorem eval_insert (x : Env R) (m : Monomial) (c : Int) (p : Polynomial) :
    eval x (insert m c p) = Int.cast c * Monomial.eval x m + eval x p := by
  induction p with
  | nil => simp only [insert]; split <;> simp [eval, *] <;> grind
  | cons a ps ih =>
    rcases a with ⟨n,d⟩
    simp only [insert]
    split
    · simp [eval, *]; grind
    · split
      · rename_i h; subst n
        split
        · rename_i hz
          have hcast : (Int.cast c : R) + Int.cast d = 0 := by
            rw [← Lean.Grind.Ring.intCast_add, hz]; grind
          simp [eval]; grind
        · simp [eval]; grind
      · split <;> simp [eval,ih] <;> grind

theorem eval_add (x : Env R) (a b : Polynomial) : eval x (add a b) = eval x a + eval x b := by
  induction a with
  | nil => simp [add,eval]; grind
  | cons p ps ih =>
    rcases p with ⟨m,c⟩
    change eval x (insert m c (add ps b)) = _
    rw [eval_insert,ih]; simp [eval]; grind

theorem eval_scale (x : Env R) (m : Monomial) (c : Int) (p : Polynomial) :
    eval x (scaleMonomial m c p) = Int.cast c * Monomial.eval x m * eval x p := by
  induction p with
  | nil => simp [scaleMonomial,eval]; grind
  | cons a ps ih =>
    rcases a with ⟨n,d⟩
    simp only [scaleMonomial,eval_insert,Monomial.eval_mul,ih,eval]; grind

theorem eval_mul (x : Env R) (a b : Polynomial) : eval x (mul a b) = eval x a * eval x b := by
  induction a with
  | nil => simp [mul,eval]; grind
  | cons p ps ih =>
    rcases p with ⟨m,c⟩
    simp only [mul,eval_add,eval_scale,ih,eval]; grind

theorem eval_neg (x : Env R) (p : Polynomial) : eval x (neg p) = -eval x p := by
  simp [neg,eval_scale,Monomial.eval]; grind

theorem eval_constant (x : Env R) (c : Int) : eval x (constant c) = Int.cast c := by
  simp [constant,eval_insert,eval,Monomial.eval]; grind

theorem eval_input (x : Env R) (i : Nat) : eval x (input i) = x i := by
  simp [input,eval,Monomial.eval]; grind

def ofExpr : Expr → Polynomial
  | .lit c => constant c
  | .input i => input i
  | .add a b => add (ofExpr a) (ofExpr b)
  | .mul a b => mul (ofExpr a) (ofExpr b)
  | .neg a => neg (ofExpr a)

theorem ofExpr_sound (e : Expr) (x : Env R) : eval x (ofExpr e) = Expr.eval x e := by
  induction e <;> simp_all [ofExpr,eval_constant,eval_input,eval_add,eval_mul,eval_neg,Expr.eval]

theorem equivalent (a b : Expr) (h : ofExpr a = ofExpr b) (x : Env R) :
    Expr.eval x a = Expr.eval x b := by
  rw [← ofExpr_sound a x,← ofExpr_sound b x,h]

theorem equivalent_jet (a b : Expr) (h : ofExpr a = ofExpr b) (x v : Env R) :
    Expr.jet x v a = Expr.jet x v b := by
  have he := equivalent a b h (fun i => (⟨x i,v i⟩ : Dual R))
  rw [Dual.eval_jet,Dual.eval_jet] at he
  exact Prod.ext (congrArg Dual.primal he) (congrArg Dual.tangent he)

end Polynomial
end AxiomAD
