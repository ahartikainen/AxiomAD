import NativeV4Accumulation

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4WeightedAccumulation
open native_guards

universe u
variable {T : Type u} [Inhabited T]

def weightedPrefix (a b src : Slice T) (update : T → T → T → T) (w : T) (i : Nat) : Prop :=
  b.length = a.length ∧ ∀ j < a.length,
    b.val[j]! = if j < i then update a.val[j]! w src.val[j]! else a.val[j]!

def weightedPost (a b src : Slice T) (update : T → T → T → T) (w : T) : Prop :=
  weightedPrefix a b src update w (min a.length src.length)

theorem weighted_initial (a src : Slice T) (update : T → T → T → T) (w : T) :
    weightedPrefix a a src update w 0 := by
  simp [weightedPrefix]

theorem weighted_extend (a b src : Slice T) (update : T → T → T → T) (w : T) (i : Nat)
    (hi : i < a.length) (hp : weightedPrefix a b src update w i) :
    weightedPrefix a (b.setAtNat i (update b.val[i]! w src.val[i]!)) src update w (i+1) := by
  refine ⟨by rw [Slice.setAtNat_length,hp.1],?_⟩
  intro j hj
  rw [Slice.getElem!_Nat_setAtNat _ _ _ _ (by have := hp.1; omega)]
  by_cases he : j=i
  · subst j; rw [hp.2 i hi]; simp
  · rw [ite_eq_right he,hp.2 j hj]
    have heq : j < i+1 ↔ j < i := by omega
    simp only [heq]

private theorem weighted_loop_spec (inst : AdjointValue T) (a b src : Slice T)
    (update : T → T → T → T) (w : T)
    (hop : ∀ x y, inst.add_weighted x w y = ok (update x w y)) (i : Usize)
    (hi : i.val ≤ min a.length src.length) (hp : weightedPrefix a b src update w i.val) :
    accumulate_weighted_loop inst b src w i ⦃ r => weightedPost a r src update w ⦄ := by
  unfold accumulate_weighted_loop
  apply loop.spec_decr_nat (fun p : Slice T × Usize => min a.length src.length-p.2.val)
    (fun p => p.2.val ≤ min a.length src.length ∧ weightedPrefix a p.1 src update w p.2.val)
    _ _ _ ?_ ⟨hi,hp⟩
  rintro ⟨b,i⟩ ⟨hi,hp⟩
  dsimp only at hi hp ⊢
  unfold accumulate_weighted_loop.body
  dsimp only
  split
  next h =>
    have hb : i.val < b.length := by simpa using h
    have ha : i.val < a.length := by have := hp.1; omega
    split
    next hs =>
      have hs' : i.val < src.length := by simpa using hs
      apply WP.spec_bind (Slice.index_usize_spec b i hb)
      intro x hx
      have hx' : x = b.val[i.val]! := by rw [hx,getElem!_pos b.val i.val hb]
      clear hx; subst x
      apply WP.spec_bind (Slice.index_usize_spec src i hs')
      intro y hy
      have hy' : y = src.val[i.val]! := by rw [hy,getElem!_pos src.val i.val hs']
      clear hy; subst y
      rw [hop]
      simp only [bind_ok]
      apply WP.spec_bind (Slice.update_spec b i (update b.val[i.val]! w src.val[i.val]!) hb)
      intro next hn; subst next
      have hm : i.val + (1#usize).val ≤ Usize.max := by have := a.property; scalar_tac
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hm)
      intro k hk
      have hk' : k.val = i.val+1 := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨⟨by omega,by simpa only [hk',Slice.set] using weighted_extend a b src update w i.val ha hp⟩,by omega⟩
    next hs =>
      have hs' : ¬ i.val < src.length := by simpa using hs
      have he : i.val = min a.length src.length := by omega
      exact (WP.spec_ok _).mpr (by simpa only [weightedPost,he] using hp)
  next h =>
    have hn : ¬ i.val < b.length := by simpa using h
    have he : i.val = min a.length src.length := by have := hp.1; omega
    exact (WP.spec_ok _).mpr (by simpa only [weightedPost,he] using hp)

theorem accumulate_weighted_spec (inst : AdjointValue T) (a src : Slice T) (update : T → T → T → T) (w : T)
    (hop : ∀ x y, inst.add_weighted x w y = ok (update x w y)) :
    accumulate_weighted inst a src w ⦃ r => weightedPost a r src update w ⦄ := by
  unfold accumulate_weighted
  exact weighted_loop_spec inst a a src update w hop _ (by simp) (by simpa using weighted_initial a src update w)

theorem weighted_lane (a b src : Slice T) (update : T → T → T → T) (w : T) (j : Nat)
    (h : weightedPost a b src update w) (ha : j < a.length) (hs : j < src.length) :
    b.val[j]! = update a.val[j]! w src.val[j]! := by
  have hh := h.2 j ha
  rw [ite_eq_left (show j < min a.length src.length by omega)] at hh
  exact hh

theorem weighted_suffix (a b src : Slice T) (update : T → T → T → T) (w : T) (j : Nat)
    (h : weightedPost a b src update w) (ha : j < a.length) (hs : src.length ≤ j) :
    b.val[j]! = a.val[j]! := by
  have hh := h.2 j ha
  rw [ite_eq_right (show ¬ j < min a.length src.length by omega)] at hh
  exact hh

/-- The order of two weighted contributions is explicit, including when both
    updates target the same adjoint span. This needs no algebraic law. -/
theorem repeated_weighted (inst : AdjointValue T) (a x y : Slice T) (update : T → T → T → T) (u v : T)
    (hop : ∀ d w s, inst.add_weighted d w s = ok (update d w s)) :
    (do let b ← accumulate_weighted inst a x u; accumulate_weighted inst b y v) ⦃ c =>
      c.length = a.length ∧ ∀ j < a.length, j < x.length → j < y.length →
        c.val[j]! = update (update a.val[j]! u x.val[j]!) v y.val[j]! ⦄ := by
  apply WP.spec_bind (accumulate_weighted_spec inst a x update u (fun d s => hop d u s))
  intro b hb
  apply WP.spec_mono (accumulate_weighted_spec inst b y update v (fun d s => hop d v s))
  intro c hc
  refine ⟨hc.1.trans hb.1,?_⟩
  intro j hj hx hy
  rw [weighted_lane b c y update v j hc (by rw [hb.1]; exact hj) hy,
      weighted_lane a b x update u j hb hj hx]

end AxiomADResearch.NativeV4WeightedAccumulation
