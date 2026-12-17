import NativeExtremaPreparationProof

namespace AxiomAD.L4Campaign.Closure09
open AxiomAD.L4Campaign.NativeExtremaPreparation
set_option autoImplicit false

theorem winner_bound (ks : List Nat) (b : Nat) (h : strictWinner ks b) :
    b < ks.length := h.1

theorem winner_value (ks : List Nat) (b : Nat) (h : strictWinner ks b) :
    ∃ v, ks[b]? = some v := by
  obtain ⟨_,v,hv,_⟩ := h
  exact ⟨v,hv⟩

theorem winner_nonempty (ks : List Nat) (b : Nat) (h : strictWinner ks b) :
    0 < ks.length := by
  have hb := h.1
  omega

theorem winner_strict_comparison (ks : List Nat) (b j v w : Nat)
    (h : strictWinner ks b) (hb : ks[b]? = some v)
    (hj : j < ks.length) (hne : j ≠ b) (hw : ks[j]? = some w) : v < w := by
  obtain ⟨_,u,hu,hs⟩ := h
  have he := Option.some.inj (hu.symm.trans hb)
  subst v
  exact hs j w hj hne hw

theorem winner_weak_comparison (ks : List Nat) (b j v w : Nat)
    (h : strictWinner ks b) (hb : ks[b]? = some v)
    (hj : j < ks.length) (hw : ks[j]? = some w) : v ≤ w := by
  by_cases he : j = b
  · subst j
    have hv := Option.some.inj (hb.symm.trans hw)
    omega
  · exact Nat.le_of_lt (winner_strict_comparison ks b j v w h hb hj he hw)

theorem winner_equal_value_index (ks : List Nat) (b j v : Nat)
    (h : strictWinner ks b) (hb : ks[b]? = some v)
    (hj : j < ks.length) (hw : ks[j]? = some v) : j = b := by
  by_contra hn
  have hh := winner_strict_comparison ks b j v v h hb hj hn hw
  omega

theorem winner_pair_determined (ks : List Nat) (b c v w : Nat)
    (hb : strictWinner ks b) (hc : strictWinner ks c)
    (hv : ks[b]? = some v) (hw : ks[c]? = some w) : b = c ∧ v = w := by
  have he : b = c := by
    by_contra hn
    have h1 := winner_strict_comparison ks b c v w hb hv hc.1 (Ne.symm hn) hw
    have h2 := winner_strict_comparison ks c b w v hc hw hb.1 hn hv
    omega
  subst c
  exact ⟨rfl,Option.some.inj (hv.symm.trans hw)⟩

theorem winner_no_empty (b : Nat) : ¬ strictWinner [] b := by
  intro h
  simpa using h.1

theorem winner_singleton (v : Nat) : strictWinner [v] 0 := by
  refine ⟨by simp,v,by simp,?_⟩
  intro j w hj hn _
  simp at hj
  omega

theorem winner_singleton_index (v b : Nat) : strictWinner [v] b ↔ b = 0 := by
  constructor
  · intro h
    have hb := h.1
    simp at hb
    omega
  · intro h
    subst b
    exact winner_singleton v

theorem winner_at_zero_of_tail (v : Nat) (ks : List Nat)
    (h : ∀ j w, j < ks.length → ks[j]? = some w → v < w) :
    strictWinner (v :: ks) 0 := by
  refine ⟨by simp,v,by simp,?_⟩
  intro j w hj hn hw
  cases j with
  | zero => contradiction
  | succ j =>
    simp at hj hw
    exact h j w hj hw

theorem winner_tail_of_zero (v : Nat) (ks : List Nat)
    (h : strictWinner (v :: ks) 0) :
    ∀ j w, j < ks.length → ks[j]? = some w → v < w := by
  intro j w hj hw
  exact winner_strict_comparison (v :: ks) 0 (j+1) v w h (by simp)
    (by simpa using hj) (by omega) (by simpa using hw)

theorem winner_cons_shift (v : Nat) (ks : List Nat) (b w : Nat)
    (h : strictWinner ks b) (hw : ks[b]? = some w) (hlt : w < v) :
    strictWinner (v :: ks) (b+1) := by
  have hb := h.1
  refine ⟨by simp only [List.length_cons]; omega,w,by simpa using hw,?_⟩
  intro j u hj hn hu
  cases j with
  | zero =>
    simp at hu
    subst u
    exact hlt
  | succ j =>
    simp at hj hu
    exact winner_strict_comparison ks b j w u h hw hj (by omega) hu

theorem winner_cons_tail (v : Nat) (ks : List Nat) (b : Nat)
    (h : strictWinner (v :: ks) (b+1)) : strictWinner ks b := by
  obtain ⟨hb,w,hw,hs⟩ := h
  simp only [List.length_cons] at hb
  refine ⟨by omega,w,by simpa using hw,?_⟩
  intro j u hj hn hu
  exact hs (j+1) u (by simpa using hj) (by omega) (by simpa using hu)

theorem winner_pair_left (a b : Nat) (h : a < b) : strictWinner [a,b] 0 := by
  apply winner_at_zero_of_tail
  intro j w hj hw
  simp at hj
  have he : j = 0 := by omega
  subst j
  simp at hw
  subst w
  exact h

theorem winner_pair_right (a b : Nat) (h : b < a) : strictWinner [a,b] 1 := by
  exact winner_cons_shift a [b] 0 b (winner_singleton b) (by simp) h

theorem winner_pair_tie (v b : Nat) : ¬ strictWinner [v,v] b := by
  intro h
  have hb := h.1
  simp at hb
  have he : b = 0 ∨ b = 1 := by omega
  rcases he with he | he
  · subst b
    have hh := winner_strict_comparison [v,v] 0 1 v v h (by simp) (by simp) (by decide) (by simp)
    omega
  · subst b
    have hh := winner_strict_comparison [v,v] 1 0 v v h (by simp) (by simp) (by decide) (by simp)
    omega

theorem winner_positive_margin (ks : List Nat) (b j v w : Nat)
    (h : strictWinner ks b) (hb : ks[b]? = some v)
    (hj : j < ks.length) (hn : j ≠ b) (hw : ks[j]? = some w) : 1 ≤ w-v := by
  have hh := winner_strict_comparison ks b j v w h hb hj hn hw
  omega

theorem winner_reject_smaller (ks : List Nat) (b j v w : Nat)
    (hb : ks[b]? = some v) (hj : j < ks.length) (hw : ks[j]? = some w)
    (hlt : w < v) : ¬ strictWinner ks b := by
  intro h
  have hh := winner_weak_comparison ks b j v w h hb hj hw
  omega

theorem winner_reject_tied_minima (ks : List Nat) (i j v : Nat)
    (hi : i < ks.length) (hj : j < ks.length) (hne : i ≠ j)
    (hvi : ks[i]? = some v) (hvj : ks[j]? = some v)
    (hmin : ∀ k w, k < ks.length → ks[k]? = some w → v ≤ w) :
    ¬ ∃ b, strictWinner ks b := by
  rintro ⟨b,hb⟩
  obtain ⟨hbnd,w,hw,hs⟩ := hb
  have hle := hmin b w hbnd hw
  by_cases he : i = b
  · have hh := hs j v hj (by omega) hvj
    omega
  · have hh := hs i v hi he hvi
    omega

end AxiomAD.L4Campaign.Closure09
