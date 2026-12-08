import NativeV4Initialization

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4Accumulation
open native_guards

universe u
variable {T : Type u} [Inhabited T]

/-- The arithmetic operation is an explicit premise, not an axiom about
    floating point. This contract checks the concrete extracted traversal. -/
def BroadcastPrefix (a b : Slice T) (add : T → T → T) (w : T) (i : Nat) : Prop :=
  b.length = a.length ∧ ∀ j < a.length,
    b.val[j]! = if j < i then add a.val[j]! w else a.val[j]!

def BroadcastPost (a b : Slice T) (add : T → T → T) (w : T) : Prop :=
  b.length = a.length ∧ ∀ j < a.length, b.val[j]! = add a.val[j]! w

theorem broadcast_initial (a : Slice T) (add : T → T → T) (w : T) :
    BroadcastPrefix a a add w 0 := by
  simp [BroadcastPrefix]

theorem broadcast_extend (a b : Slice T) (add : T → T → T) (w : T) (i : Nat)
    (hi : i < a.length) (hp : BroadcastPrefix a b add w i) :
    BroadcastPrefix a (b.setAtNat i (add b.val[i]! w)) add w (i+1) := by
  refine ⟨by rw [Slice.setAtNat_length,hp.1],?_⟩
  intro j hj
  rw [Slice.getElem!_Nat_setAtNat _ _ _ _ (by have := hp.1; omega)]
  by_cases he : j=i
  · subst j; rw [hp.2 i hi]; simp
  · rw [ite_eq_right he,hp.2 j hj]
    have heq : j < i+1 ↔ j < i := by omega
    simp only [heq]

private theorem broadcast_loop_spec (inst : AdjointValue T) (a b : Slice T)
    (add : T → T → T) (w : T)
    (hop : ∀ x, inst.add_contribution x w = ok (add x w)) (i : Usize)
    (hi : i.val ≤ a.length) (hp : BroadcastPrefix a b add w i.val) :
    accumulate_broadcast_loop inst b w i ⦃ r => BroadcastPost a r add w ⦄ := by
  unfold accumulate_broadcast_loop
  apply loop.spec_decr_nat (fun p : Slice T × Usize => a.length-p.2.val)
    (fun p => p.2.val ≤ a.length ∧ BroadcastPrefix a p.1 add w p.2.val)
    _ _ _ ?_ ⟨hi,hp⟩
  rintro ⟨b,i⟩ ⟨hi,hp⟩
  dsimp only at hi hp ⊢
  unfold accumulate_broadcast_loop.body
  dsimp only
  split
  next h =>
    have hb : i.val < b.length := by simpa using h
    have ha : i.val < a.length := by have := hp.1; omega
    apply WP.spec_bind (Slice.index_usize_spec b i hb)
    intro x hx
    have hx' : x = b.val[i.val]! := by rw [hx,getElem!_pos b.val i.val hb]
    clear hx; subst x
    rw [hop]
    simp only [bind_ok]
    apply WP.spec_bind (Slice.update_spec b i (add b.val[i.val]! w) hb)
    intro next hn; subst next
    have hm : i.val + (1#usize).val ≤ Usize.max := by have := a.property; scalar_tac
    apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hm)
    intro k hk
    have hk' : k.val = i.val+1 := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨⟨by omega,by simpa only [hk',Slice.set] using broadcast_extend a b add w i.val ha hp⟩,by omega⟩
  next h =>
    have hn : ¬ i.val < b.length := by simpa using h
    have he : i.val = a.length := by have := hp.1; omega
    apply (WP.spec_ok _).mpr
    exact ⟨hp.1,fun j hj => by simpa [he,hj] using hp.2 j hj⟩

theorem accumulate_broadcast_spec (inst : AdjointValue T) (a : Slice T) (add : T → T → T) (w : T)
    (hop : ∀ x, inst.add_contribution x w = ok (add x w)) :
    accumulate_broadcast inst a w ⦃ r => BroadcastPost a r add w ⦄ := by
  unfold accumulate_broadcast
  exact broadcast_loop_spec inst a a add w hop _ (by simp) (by simpa using broadcast_initial a add w)

/-- Two contributions to the same destination are retained in order; no
    associativity, commutativity, distributivity or exact arithmetic assumed. -/
theorem repeated_broadcast (inst : AdjointValue T) (a : Slice T) (add : T → T → T) (u v : T)
    (hop : ∀ x w, inst.add_contribution x w = ok (add x w)) :
    (do let b ← accumulate_broadcast inst a u; accumulate_broadcast inst b v) ⦃ c =>
      c.length = a.length ∧ ∀ j < a.length, c.val[j]! = add (add a.val[j]! u) v ⦄ := by
  apply WP.spec_bind (accumulate_broadcast_spec inst a add u (fun x => hop x u))
  intro b hb
  apply WP.spec_mono (accumulate_broadcast_spec inst b add v (fun x => hop x v))
  intro c hc
  refine ⟨hc.1.trans hb.1,?_⟩
  intro j hj
  rw [hc.2 j (by rw [hb.1]; exact hj),hb.2 j hj]

end AxiomADResearch.NativeV4Accumulation
