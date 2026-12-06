import AxiomAD.Expr

/-! Exact dual numbers. A second interpretation of the polynomial IR gives
first-order certificates without assuming that equality of numerical samples
implies equality of derivatives. -/
namespace AxiomAD

structure Dual (R : Type) where
  primal : R
  tangent : R
  deriving Repr, DecidableEq

namespace Dual
variable {R : Type} [Lean.Grind.CommRing R]
local instance : IntCast R := Lean.Grind.Ring.intCast
local instance : NatCast R := Lean.Grind.Semiring.natCast

def add (a b : Dual R) : Dual R := ⟨a.primal+b.primal,a.tangent+b.tangent⟩
def mul (a b : Dual R) : Dual R := ⟨a.primal*b.primal,a.tangent*b.primal+a.primal*b.tangent⟩
def neg (a : Dual R) : Dual R := ⟨-a.primal,-a.tangent⟩
def ofNat (n : Nat) : Dual R := ⟨Nat.cast n,0⟩
def ofInt (n : Int) : Dual R := ⟨Int.cast n,0⟩
def pow (a : Dual R) : Nat → Dual R
  | 0 => ofNat 1
  | n+1 => mul (pow a n) a

instance : Lean.Grind.CommRing (Dual R) where
  add := add
  mul := mul
  neg := neg
  sub a b := add a (neg b)
  natCast := ⟨ofNat⟩
  ofNat n := ⟨ofNat n⟩
  nsmul := ⟨fun n a => mul (ofNat n) a⟩
  npow := ⟨pow⟩
  intCast := ⟨ofInt⟩
  zsmul := ⟨fun n a => mul (ofInt n) a⟩
  add_zero a := by
    change add a (ofNat 0) = a
    cases a; simp [add,ofNat]; grind
  add_comm a b := by
    change add a b = add b a
    cases a; cases b; simp [add]; grind
  add_assoc a b c := by
    change add (add a b) c = add a (add b c)
    cases a; cases b; cases c; simp [add]; grind
  mul_assoc a b c := by
    change mul (mul a b) c = mul a (mul b c)
    cases a; cases b; cases c; simp [mul]; grind
  mul_one a := by
    change mul a (ofNat 1) = a
    cases a; simp [mul,ofNat]; grind
  one_mul a := by
    change mul (ofNat 1) a = a
    cases a; simp [mul,ofNat]; grind
  left_distrib a b c := by
    change mul a (add b c) = add (mul a b) (mul a c)
    cases a; cases b; cases c; simp [mul,add]; grind
  right_distrib a b c := by
    change mul (add a b) c = add (mul a c) (mul b c)
    cases a; cases b; cases c; simp [mul,add]; grind
  zero_mul a := by
    change mul (ofNat 0) a = ofNat 0
    cases a; simp [mul,ofNat]; grind
  mul_zero a := by
    change mul a (ofNat 0) = ofNat 0
    cases a; simp [mul,ofNat]; grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change ofNat (n+1) = add (ofNat n) (ofNat 1)
    simp [ofNat,add]; grind
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel a := by
    change add (neg a) a = ofNat 0
    cases a; simp [neg,add,ofNat]; grind
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := by
    change mul (ofInt (-i)) a = neg (mul (ofInt i) a)
    cases a; simp [ofInt,mul,neg]; grind
  zsmul_natCast_eq_nsmul n a := by
    change mul (ofInt (Int.ofNat n)) a = mul (ofNat n) a
    have h : (Int.cast (Int.ofNat n) : R) = Nat.cast n :=
      (Lean.Grind.Ring.intCast_ofNat n).trans (Lean.Grind.Semiring.ofNat_eq_natCast n)
    simp only [ofInt,ofNat,h]
  intCast_ofNat n := by
    change ofInt (Int.ofNat n) = ofNat n
    have h : (Int.cast (Int.ofNat n) : R) = Nat.cast n :=
      (Lean.Grind.Ring.intCast_ofNat n).trans (Lean.Grind.Semiring.ofNat_eq_natCast n)
    simp only [ofInt,ofNat,h]
  intCast_neg i := by
    change ofInt (-i) = neg (ofInt i)
    simp [ofInt,neg]; grind
  mul_comm a b := by
    change mul a b = mul b a
    cases a; cases b; simp [mul]; grind

theorem eval_jet (e : Expr) (x v : Env R) :
    Expr.eval (fun i => (⟨x i,v i⟩ : Dual R)) e = ⟨(Expr.jet x v e).1,(Expr.jet x v e).2⟩ := by
  induction e <;> simp_all [Expr.eval, Expr.jet] <;> rfl

end Dual
end AxiomAD
