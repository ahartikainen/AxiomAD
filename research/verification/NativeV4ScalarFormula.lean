import NativeGuards

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4ScalarFormula
open native_guards

universe u
structure Operations (T : Type u) where
  add : T → T → T
  sub : T → T → T
  mul : T → T → T
  div : T → T → T
  neg : T → T

/-- Explicit primitive correspondence premise. The floating-point instances
    of the Rust trait have not yet been proved to satisfy this relation. -/
structure ArithmeticRefines {T : Type u} (inst : ScalarArithmetic T) (ops : Operations T) : Prop where
  plus : ∀ a b, inst.plus a b = ok (ops.add a b)
  minus : ∀ a b, inst.minus a b = ok (ops.sub a b)
  times : ∀ a b, inst.times a b = ok (ops.mul a b)
  quotient : ∀ a b, inst.quotient a b = ok (ops.div a b)
  opposite : ∀ a, inst.opposite a = ok (ops.neg a)

def laneSpec {T : Type u} (ops : Operations T) (op : Nat) (old x y w : T) : Option T :=
  if op = 0 then some (ops.add x y)
  else if op = 1 then some (ops.sub x y)
  else if op = 2 then some (ops.mul x y)
  else if op = 3 then some (ops.mul w x)
  else if op = 4 then some (ops.add old (ops.mul w x))
  else if op = 5 then some (ops.add old (ops.mul x y))
  else none

variable {T : Type u}

theorem lane_value_spec (inst : ScalarArithmetic T) (ops : Operations T)
    (h : ArithmeticRefines inst ops) (op : U8) (old x y w : T) :
    lane_value inst op old x y w = ok (laneSpec ops op.val old x y w) := by
  unfold lane_value
  have h0 : (0#8#uscalar : U8).val = 0 := by decide
  have h1 : (1#8#uscalar : U8).val = 1 := by decide
  have h2 : (2#8#uscalar : U8).val = 2 := by decide
  have h3 : (3#8#uscalar : U8).val = 3 := by decide
  have h4 : (4#8#uscalar : U8).val = 4 := by decide
  have h5 : (5#8#uscalar : U8).val = 5 := by decide
  split <;> simp_all [laneSpec,h.plus,h.minus,h.times]

theorem lane_tag_valid (ops : Operations T) (op : Nat) (old x y w : T) :
    (laneSpec ops op old x y w).isSome = true ↔ op ≤ 5 := by
  by_cases h0 : op = 0
  · simp [laneSpec,h0]
  by_cases h1 : op = 1
  · simp [laneSpec,h1]
  by_cases h2 : op = 2
  · simp [laneSpec,h2]
  by_cases h3 : op = 3
  · simp [laneSpec,h3]
  by_cases h4 : op = 4
  · simp [laneSpec,h4]
  by_cases h5 : op = 5
  · simp [laneSpec,h5]
  simp [laneSpec,h0,h1,h2,h3,h4,h5]
  omega

theorem jet_add_spec (inst : ScalarArithmetic T) (ops : Operations T)
    (h : ArithmeticRefines inst ops) (a b : T × T) :
    jet_add inst a b = ok (ops.add a.1 b.1,ops.add a.2 b.2) := by
  rcases a with ⟨av,ad⟩; rcases b with ⟨bv,bd⟩
  simp [jet_add,h.plus]

theorem jet_sub_spec (inst : ScalarArithmetic T) (ops : Operations T)
    (h : ArithmeticRefines inst ops) (a b : T × T) :
    jet_sub inst a b = ok (ops.sub a.1 b.1,ops.sub a.2 b.2) := by
  rcases a with ⟨av,ad⟩; rcases b with ⟨bv,bd⟩
  simp [jet_sub,h.minus]

theorem jet_mul_spec (inst : ScalarArithmetic T) (ops : Operations T)
    (h : ArithmeticRefines inst ops) (a b : T × T) :
    jet_mul inst a b = ok (ops.mul a.1 b.1,ops.add (ops.mul a.2 b.1) (ops.mul a.1 b.2)) := by
  rcases a with ⟨av,ad⟩; rcases b with ⟨bv,bd⟩
  simp [jet_mul,h.plus,h.times]

theorem jet_div_spec (inst : ScalarArithmetic T) (ops : Operations T)
    (h : ArithmeticRefines inst ops) (a b : T × T) :
    jet_div inst a b = ok (ops.div a.1 b.1,ops.div (ops.sub a.2 (ops.mul (ops.div a.1 b.1) b.2)) b.1) := by
  rcases a with ⟨av,ad⟩; rcases b with ⟨bv,bd⟩
  simp [jet_div,h.quotient,h.minus,h.times]

theorem jet_neg_spec (inst : ScalarArithmetic T) (ops : Operations T)
    (h : ArithmeticRefines inst ops) (a : T × T) :
    jet_neg inst a = ok (ops.neg a.1,ops.neg a.2) := by
  rcases a with ⟨av,ad⟩
  simp [jet_neg,h.opposite]

theorem square_parts_spec (inst : ScalarArithmetic T) (ops : Operations T)
    (h : ArithmeticRefines inst ops) (x two : T) :
    square_parts inst x two = ok (ops.mul x x, ops.mul two x, two) := by
  simp [square_parts,h.times]

theorem reciprocal_parts_spec (inst : ScalarArithmetic T) (ops : Operations T)
    (h : ArithmeticRefines inst ops) (x one two : T) :
    reciprocal_parts inst x one two =
      (let y := ops.div one x; ok (y, ops.mul (ops.neg y) y, ops.mul (ops.mul (ops.mul two y) y) y)) := by
  simp [reciprocal_parts,h.quotient,h.opposite,h.times]

theorem sqrt_parts_spec (inst : RootFma T) (ops : Operations T) (root : T → T)
    (h : ArithmeticRefines inst.ScalarArithmeticInst ops) (hr : ∀ x, inst.root x = ok (root x))
    (x one two : T) :
    sqrt_parts inst x one two =
      (let y := root x; let slope := ops.div one (ops.mul two y);
       ok (y,slope,ops.div (ops.neg (ops.div slope x)) two)) := by
  simp [sqrt_parts,h.times,h.quotient,h.opposite,hr]

theorem fma_value_spec (inst : RootFma T) (fused : T → T → T → T)
    (hf : ∀ a b c, inst.fused a b c = ok (fused a b c)) (a b c : T) :
    fma_value inst a b c = ok (fused a b c) := by
  simp [fma_value,hf]

theorem div_parts_spec (inst : ScalarArithmetic T) (ops : Operations T)
    (h : ArithmeticRefines inst ops) (a b one two : T) :
    div_parts inst a b one two =
      (let y := ops.div a b; let inv := ops.div one b;
       ok (y,inv,ops.div (ops.neg y) b,ops.mul (ops.neg inv) inv,
           ops.mul (ops.mul (ops.mul two y) inv) inv)) := by
  simp [div_parts,h.quotient,h.opposite,h.times]

end AxiomADResearch.NativeV4ScalarFormula
