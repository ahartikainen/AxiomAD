import Mathlib.Algebra.BigOperators.Ring.Finset

namespace AxiomADResearch.SeenAdjoint

/-- The `seen` flag makes the stored payload irrelevant until first write.
    Model the exact scalar or vector-valued adjoint slots, not Rust memory. -/
structure Slot (K : Type) where
  seen : Bool
  payload : K

def Slot.read [Zero K] (a : Slot K) : K := if a.seen then a.payload else 0

def Slot.clear (a : Slot K) : Slot K := ⟨false, a.payload⟩

def Slot.add [Add K] (a : Slot K) (v : K) : Slot K :=
  ⟨true, if a.seen then a.payload+v else v⟩

theorem clear_zero [Zero K] (a : Slot K) : a.clear.read = 0 := rfl

theorem first_write [Add K] (a : Slot K) (v : K) : a.clear.add v = ⟨true,v⟩ := rfl

theorem add_read [AddZeroClass K] (a : Slot K) (v : K) :
    (a.add v).read = a.read+v := by
  cases a with
  | mk seen value => cases seen <;> simp [Slot.add, Slot.read]

abbrev Lazy (n : Nat) (K : Type) := Fin n → Slot K
abbrev Dense (n : Nat) (K : Type) := Fin n → K

def observe [Zero K] (a : Lazy n K) : Dense n K := fun j => (a j).read

def reset (a : Lazy n K) : Lazy n K := fun j => (a j).clear

def addAt [Add K] (a : Lazy n K) (j : Fin n) (v : K) : Lazy n K :=
  fun i => if i = j then (a i).add v else a i

def denseAddAt [Add K] (a : Dense n K) (j : Fin n) (v : K) : Dense n K :=
  fun i => if i = j then a i+v else a i

def clearAt (a : Lazy n K) (j : Fin n) : Lazy n K :=
  fun i => if i = j then (a i).clear else a i

def denseClearAt [Zero K] (a : Dense n K) (j : Fin n) : Dense n K :=
  fun i => if i = j then 0 else a i

theorem reset_zero [Zero K] (a : Lazy n K) : observe (reset a) = fun _ => 0 := rfl

theorem observe_add_at [AddZeroClass K] (a : Lazy n K) (j : Fin n) (v : K) :
    observe (addAt a j v) = denseAddAt (observe a) j v := by
  funext i
  by_cases h : i = j <;> simp [observe, addAt, denseAddAt, h, add_read]

theorem observe_clear_at [Zero K] (a : Lazy n K) (j : Fin n) :
    observe (clearAt a j) = denseClearAt (observe a) j := by
  funext i
  by_cases h : i = j <;> simp [observe, clearAt, denseClearAt, h, clear_zero]

/-- Local Jacobian entries for one scalar register. Addresses may repeat,
    e.g. the two operands of x*x. The values are from a fixed forward pass. -/
structure Instruction (n : Nat) (K : Type) where
  dst : Fin n
  edges : List (Fin n × K)

def propagate [Mul K] [Add K] (a : Lazy n K) (edges : List (Fin n × K)) (w : K) : Lazy n K :=
  edges.foldl (fun g e => addAt g e.1 (w*e.2)) a

def densePropagate [Mul K] [Add K] (a : Dense n K) (edges : List (Fin n × K)) (w : K) : Dense n K :=
  edges.foldl (fun g e => denseAddAt g e.1 (w*e.2)) a

theorem observe_propagate [Mul K] [AddZeroClass K] (a : Lazy n K) (edges : List (Fin n × K)) (w : K) :
    observe (propagate a edges w) = densePropagate (observe a) edges w := by
  induction edges generalizing a with
  | nil => rfl
  | cons e es ih =>
    simp only [propagate, densePropagate, List.foldl_cons]
    rw [show observe (List.foldl (fun g e => addAt g e.1 (w*e.2)) (addAt a e.1 (w*e.2)) es) =
        densePropagate (observe (addAt a e.1 (w*e.2))) es w from ih _]
    rw [observe_add_at]
    rfl

theorem dense_propagate_zero [Semiring K]
    (a : Dense n K) (edges : List (Fin n × K)) : densePropagate a edges 0 = a := by
  induction edges generalizing a with
  | nil => rfl
  | cons e es ih =>
    have he : denseAddAt a e.1 (0*e.2) = a := by
      funext i
      simp [denseAddAt]
    simp only [densePropagate, List.foldl_cons, he]
    exact ih a

/-- Reverse step: skip an unseen destination entirely; after processing
    a seen destination, mark its adjoint dead. The dense reference instead
    always propagates, including zero, and explicitly zeros the destination. -/
def step [Mul K] [Add K] (a : Lazy n K) (i : Instruction n K) : Lazy n K :=
  if (a i.dst).seen then clearAt (propagate a i.edges (a i.dst).payload) i.dst else a

def denseStep [Mul K] [Add K] [Zero K] (a : Dense n K) (i : Instruction n K) : Dense n K :=
  denseClearAt (densePropagate a i.edges (a i.dst)) i.dst

theorem step_correct [Semiring K] (a : Lazy n K) (i : Instruction n K) :
    observe (step a i) = denseStep (observe a) i := by
  by_cases h : (a i.dst).seen = true
  · simp only [step, h, ite_true, observe_clear_at, observe_propagate, denseStep]
    have hw : observe a i.dst = (a i.dst).payload := by simp [observe, Slot.read, h]
    rw [hw]
  · have hw : observe a i.dst = 0 := by simp [observe, Slot.read, h]
    simp only [step, h, denseStep, hw, dense_propagate_zero]
    funext j
    by_cases hj : j = i.dst <;> simp [denseClearAt, hj, hw]

def run [Mul K] [Add K] (a : Lazy n K) (code : List (Instruction n K)) : Lazy n K :=
  code.foldl step a

def denseRun [Mul K] [Add K] [Zero K] (a : Dense n K) (code : List (Instruction n K)) : Dense n K :=
  code.foldl denseStep a

theorem run_correct [Semiring K] (a : Lazy n K) (code : List (Instruction n K)) :
    observe (run a code) = denseRun (observe a) code := by
  induction code generalizing a with
  | nil => rfl
  | cons i is ih =>
    simp only [run, denseRun, List.foldl_cons]
    rw [show observe (List.foldl step (step a i) is) = denseRun (observe (step a i)) is from ih _]
    rw [step_correct]
    rfl

/-- Reusing arbitrary stale workspace data cannot change the observed
    result, after reset and insertion of the new reverse seed. The exact
    proof is conditional on the supplied local Jacobian entries and schedule. -/
theorem reuse_correct [Semiring K] (old : Lazy n K) (output : Fin n) (w : K)
    (code : List (Instruction n K)) :
    observe (run (addAt (reset old) output w) code) =
      denseRun (denseAddAt (fun _ => 0) output w) code := by
  rw [run_correct, observe_add_at, reset_zero]

end AxiomADResearch.SeenAdjoint

open AxiomADResearch.SeenAdjoint in
#eval show IO Unit from do
  let old : Lazy 3 ℤ := fun i => ⟨true, (i.val : ℤ)+99⟩
  let code : List (Instruction 3 ℤ) := [⟨2, [(1,3)]⟩, ⟨1, [(0,2),(0,2)]⟩]
  let result := observe (run (addAt (reset old) 2 1) code)
  unless (List.finRange 3).map result == [12,0,0] do
    throw (IO.userError "stale and repeated adjoint fixture")
