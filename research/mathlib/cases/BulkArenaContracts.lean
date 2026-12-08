import TypedArenaContracts

namespace AxiomADResearch.BulkArenaContracts
open TypedArenaContracts

/-- The runtime's inclusive first/last schedule corresponds to a half-open
    lifetime with exclusive endpoint last+1. -/
def block (offset width first last : Nat) : Allocation := ⟨offset,width,first,last+1⟩

theorem block_live (offset width first last event : Nat) :
    live (block offset width first last) event ↔ first ≤ event ∧ event ≤ last := by
  simp [live,block,Nat.lt_succ_iff]

def inside (a : Allocation) (i : Nat) : Prop := a.offset ≤ i ∧ i < a.offset+a.size
instance (a : Allocation) (i : Nat) : Decidable (inside a i) := inferInstanceAs (Decidable (_ ∧ _))

/-- Whole-span disjointness at a common live event, not just distinct base
    addresses. Both source and destination must be retained for that event. -/
theorem live_disjoint {a b : Allocation} {t i : Nat} (h : safePair a b)
    (ha : live a t) (hb : live b t) (hi : inside b i) : ¬ inside a i := by
  unfold safePair at h
  unfold live at ha hb
  unfold inside at hi ⊢
  omega

/-- Writing an entire vector in the physical arena. -/
def write {α : Type} (mem : Nat → α) (a : Allocation) (v : Nat → α) : Nat → α :=
  fun i => if inside a i then v (i-a.offset) else mem i

theorem write_inside {α : Type} (mem : Nat → α) (a : Allocation) (v : Nat → α)
    (j : Nat) (hj : j < a.size) : write mem a v (a.offset+j) = v j := by
  have h : inside a (a.offset+j) := by unfold inside; omega
  simp [write,h]

theorem write_other_live {α : Type} (mem : Nat → α) (a b : Allocation) (v : Nat → α)
    (h : safePair a b) {t j : Nat} (ha : live a t) (hb : live b t) (hj : j < b.size) :
    write mem a v (b.offset+j) = mem (b.offset+j) := by
  have hi : inside b (b.offset+j) := by unfold inside; omega
  simp [write,live_disjoint h ha hb hi]

/-- Zeroing a newly live adjoint span removes stale contents. It does not
    rely on the previous physical contents or the lifetime's previous owner. -/
def clear {α : Type} [Zero α] (mem : Nat → α) (a : Allocation) : Nat → α :=
  write mem a (fun _ => 0)

theorem clear_zero {α : Type} [Zero α] (mem : Nat → α) (a : Allocation)
    (j : Nat) (hj : j < a.size) : clear mem a (a.offset+j) = 0 :=
  write_inside mem a _ j hj

theorem clear_preserves_live {α : Type} [Zero α] (mem : Nat → α) (a b : Allocation)
    (h : safePair a b) {t j : Nat} (ha : live a t) (hb : live b t) (hj : j < b.size) :
    clear mem a (b.offset+j) = mem (b.offset+j) := write_other_live mem a b _ h ha hb hj

def accum {α : Type} [Add α] (mem : Nat → α) (a : Allocation) (v : Nat → α) : Nat → α :=
  write mem a (fun j => mem (a.offset+j)+v j)

theorem accum_inside {α : Type} [Add α] (mem : Nat → α) (a : Allocation) (v : Nat → α)
    (j : Nat) (hj : j < a.size) : accum mem a v (a.offset+j) = mem (a.offset+j)+v j :=
  write_inside mem a _ j hj

theorem accum_preserves_live {α : Type} [Add α] (mem : Nat → α) (a b : Allocation) (v : Nat → α)
    (h : safePair a b) {t j : Nat} (ha : live a t) (hb : live b t) (hj : j < b.size) :
    accum mem a v (b.offset+j) = mem (b.offset+j) := write_other_live mem a b _ h ha hb hj

def accumulate {α : Type} [Add α] (mem : Nat → α) (a : Allocation) (xs : List (Nat → α)) : Nat → α :=
  xs.foldl (fun m v => accum m a v) mem

/-- A sequence of contributions implements ordered accumulation, including
    two distinct updates to the same logical operand. -/
theorem accumulation_order {α : Type} [Add α] (mem : Nat → α) (a : Allocation)
    (xs : List (Nat → α)) (j : Nat) (hj : j < a.size) :
    accumulate mem a xs (a.offset+j) = xs.foldl (fun s v => s+v j) (mem (a.offset+j)) := by
  induction xs generalizing mem with
  | nil => rfl
  | cons v xs ih => simp only [accumulate,List.foldl_cons]; rw [← accumulate, ih,accum_inside mem a v j hj]

theorem initialized_accumulation {α : Type} [Zero α] [Add α] (mem : Nat → α) (a : Allocation)
    (xs : List (Nat → α)) (j : Nat) (hj : j < a.size) :
    accumulate (clear mem a) a xs (a.offset+j) = xs.foldl (fun s v => s+v j) 0 := by
  rw [accumulation_order _ _ _ _ hj,clear_zero _ _ _ hj]

/-- A zero-and-accumulate lifetime is independent of every previous owner. -/
theorem reuse_independent {α : Type} [Zero α] [Add α] (m1 m2 : Nat → α) (a : Allocation)
    (xs : List (Nat → α)) (j : Nat) (hj : j < a.size) :
    accumulate (clear m1 a) a xs (a.offset+j) = accumulate (clear m2 a) a xs (a.offset+j) := by
  rw [initialized_accumulation _ _ _ _ hj,initialized_accumulation _ _ _ _ hj]

end AxiomADResearch.BulkArenaContracts
