import NativeV4Allocation

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4ActivityEvents
open native_guards AxiomADResearch.NativeV4Allocation

/-- Independent specification of the earliest known adjoint arrival. -/
def arrival (old : Option Usize) (event : Usize) : Nat :=
  match old with
  | none => event.val
  | some v => min v.val event.val

theorem first_arrival_spec (old : Option Usize) (event : Usize) :
    first_arrival old event ⦃ r => r.val = arrival old event ⦄ := by
  cases old with
  | none => simp [first_arrival,arrival]
  | some v =>
    simp only [first_arrival, arrival]
    split
    next h => simp [Nat.min_eq_left (show v.val ≤ event.val from h)]
    next h => simp [Nat.min_eq_right (show event.val ≤ v.val by have hh : ¬ v.val ≤ event.val := h; omega)]

theorem arrival_before_new (old : Option Usize) (event : Usize) : arrival old event ≤ event.val := by
  cases old <;> simp [arrival]

theorem arrival_before_old (old event : Usize) : arrival (some old) event ≤ old.val := by
  simp [arrival]

theorem arrival_is_event (old event : Usize) :
    arrival (some old) event = old.val ∨ arrival (some old) event = event.val := by
  change min old.val event.val = old.val ∨ min old.val event.val = event.val
  omega

def operandValue (active : Slice Bool) (a : Option Usize) : Option Bool :=
  match a with
  | none => some false
  | some i => if i.val < active.length then some active.val[i.val]! else none

def pairValue (active : Slice Bool) (a b : Option Usize) : Option Bool :=
  match operandValue active a, operandValue active b with
  | some x, some y => some (x || y)
  | _, _ => none

theorem operand_activity_spec (active : Slice Bool) (a : Option Usize) :
    operand_activity active a ⦃ r => r = operandValue active a ⦄ := by
  cases a with
  | none => simp [operand_activity, operandValue]
  | some i =>
    unfold operand_activity operandValue
    dsimp only
    split
    next h =>
      have hb : i.val < active.length := by simpa using h
      apply WP.spec_bind (Slice.index_usize_spec active i hb)
      intro b hb'
      simp [hb, hb']
    next h =>
      have hb : ¬ i.val < active.length := by simpa using h
      simp [hb]

theorem pair_activity_spec (active : Slice Bool) (a b : Option Usize) :
    pair_activity active a b ⦃ r => r = pairValue active a b ⦄ := by
  unfold pair_activity
  apply WP.spec_bind (operand_activity_spec active a)
  intro x hx
  subst x
  cases ha : operandValue active a with
  | none => simp [pairValue,ha]
  | some x =>
    dsimp only
    apply WP.spec_bind (operand_activity_spec active b)
    intro y hy
    subst y
    cases hb : operandValue active b with
    | none => simp [pairValue,ha,hb]
    | some y =>
      dsimp only
      apply WP.spec_bind (binary_activity_spec x y)
      intro v hv
      simp [pairValue,ha,hb,hv]

theorem activity_invalid_left (active : Slice Bool) (a : Usize) (b : Option Usize)
    (h : active.length ≤ a.val) : pairValue active (some a) b = none := by
  simp [pairValue,operandValue,show ¬ a.val < active.length by omega]

theorem activity_invalid_right (active : Slice Bool) (a : Option Usize) (b : Usize)
    (h : active.length ≤ b.val) : pairValue active a (some b) = none := by
  unfold pairValue
  cases operandValue active a <;> simp [operandValue,show ¬ b.val < active.length by omega]

theorem activity_both_absent (active : Slice Bool) : pairValue active none none = some false := by rfl

theorem activity_two_operands (active : Slice Bool) (a b : Usize)
    (ha : a.val < active.length) (hb : b.val < active.length) :
    pairValue active (some a) (some b) = some (active.val[a.val]! || active.val[b.val]!) := by
  simp [pairValue,operandValue,ha,hb]

end AxiomADResearch.NativeV4ActivityEvents
