import Descriptor
import NativeCertifiedRequest

/-! Actual Rust shape encoding and the admitted arithmetic descriptor.
The outer public Op-to-ArithmeticOp match is a separate boundary. -/
namespace AxiomADResearch.NativeDescriptorProof
open Aeneas Aeneas.Std Result descriptor NativeCertifiedRequest NativeShapedNormalize
set_option autoImplicit false
set_option maxHeartbeats 1000000

def shapeModel : descriptor.Shape → NativeShapedNormalize.Shape
  | .Scalar => .scalar
  | .Vector n => .vector n.val

def shapePost (s : descriptor.Shape) (r : Option (U64 × Usize)) : Prop :=
  match s with
  | .Scalar => ∃ a b, r = some (a,b) ∧ a.val = 0 ∧ b.val = 1
  | .Vector n => if 0 < n.val ∧ n.val ≤ 24 then
      ∃ a b, r = some (a,b) ∧ a.val = 1 ∧ b.val = n.val else r = none

theorem shape_code_spec (s : descriptor.Shape) : shape_code s ⦃ r => shapePost s r ⦄ := by
  cases s with
  | Scalar => simp [shape_code, shapePost, WP.spec_ok]
  | Vector n =>
    unfold shape_code shapePost
    dsimp only
    split
    next h =>
      have hn : n.val = 0 := by simpa using congrArg (fun x : Usize => x.val) h
      simp [hn, WP.spec_ok]
    next h =>
      have hn : 0 < n.val := by
        by_contra hn
        apply h
        apply UScalar.eq_of_val_eq
        simp; omega
      split
      next h =>
        have hv : 24 < n.val := by simpa using h
        simp [WP.spec_ok, show ¬ (0 < n.val ∧ n.val ≤ 24) by omega]
      next h =>
        have hv : n.val ≤ 24 := by simpa using h
        simp [WP.spec_ok, hn, hv]

def opModel : ArithmeticOp → NativeShapedNormalize.Op
  | .Literal a => .literal a.val
  | .Add a b => .binary .add a.val b.val
  | .Sub a b => .binary .sub a.val b.val
  | .Mul a b => .binary .mul a.val b.val
  | .Scale a b => .scale a.val b.val
  | .Sum a => .sum a.val
  | .Neg a => .special .neg a.val
  | .Square a => .special .square a.val
  | .Reciprocal a => .special .reciprocal a.val
  | .Divide a => .special .divide a.val
  | .Sqrt a => .special .sqrt a.val
  | .Fma a => .special .fma a.val

def rowWords (r : U64 × U64 × U64) : List Nat := [r.1.val,r.2.1.val,r.2.2.val]

theorem op_code_spec (op : ArithmeticOp) (hplatform : Usize.max ≤ U64.max) :
    op_code op ⦃ r => rowWords r = NativeCertifiedRequest.opCode (opModel op) ⦄ := by
  cases op <;> unfold op_code opModel <;> dsimp only
  all_goals
    apply WP.spec_bind (UScalar.cast_inBounds_spec .U64 _ (by have := Usize.max; scalar_tac))
    intro a ha
    try (apply WP.spec_bind (UScalar.cast_inBounds_spec .U64 _ (by scalar_tac)); intro b hb)
    simp_all [WP.spec_ok,rowWords,NativeCertifiedRequest.opCode]

theorem op_parse_roundtrip (op : ArithmeticOp) (hplatform : Usize.max ≤ U64.max) :
    op_code op ⦃ r => parseOp (rowWords r) = some (opModel op) ⦄ := by
  apply WP.spec_mono (op_code_spec op hplatform)
  intro r hr
  rw [hr]
  cases op <;> rfl

theorem output_split_spec (active words radii : Usize) :
    output_split active words radii ⦃ r =>
      match r with
      | none => ¬ (active.val ≤ 24 ∧ words.val = 1+2*active.val ∧ radii.val = words.val)
      | some split => active.val ≤ 24 ∧ words.val = 1+2*active.val ∧ radii.val = words.val ∧ split.val = 1+active.val ⦄ := by
  unfold output_split
  split
  next h =>
    have hb : 24 < active.val := by simpa using h
    simp [WP.spec_ok]; omega
  next h =>
    have hb : active.val ≤ 24 := by simpa using h
    apply WP.spec_bind (Usize.mul_spec (x:=2#usize) (y:=active) (by scalar_tac))
    intro t ht
    have ht' : t.val = 2*active.val := by scalar_tac
    apply WP.spec_bind (Usize.add_spec (x:=1#usize) (y:=t) (by scalar_tac))
    intro w hw
    have hw' : w.val = 1+2*active.val := by scalar_tac
    split
    next h =>
      have hn : words.val ≠ w.val := fun he => (show words ≠ w from by simpa using h) (UScalar.eq_of_val_eq he)
      simp [WP.spec_ok]; omega
    next h =>
      have he : words.val = w.val := by simpa using h
      split
      next h =>
        have hn : radii.val ≠ words.val := fun he => (show radii ≠ words from by simpa using h) (UScalar.eq_of_val_eq he)
        simp [WP.spec_ok]; omega
      next h =>
        have hr : radii.val = words.val := by simpa using h
        apply WP.spec_bind (Usize.add_spec (x:=1#usize) (y:=active) (by scalar_tac))
        intro s hs
        simp [WP.spec_ok, hb, he, hw', hr, hs]

end AxiomADResearch.NativeDescriptorProof
