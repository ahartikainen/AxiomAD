import NativeGuards

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeBinary64Scale
open native_guards

def scalePost (n : Nat) (o : Option U128) : Prop :=
  match o with
  | none => U128.max < n
  | some v => v.val = n

/-- Exact, total coefficient alignment, including a proof of overflow on None. -/
theorem exact_scale_spec (a : U128) (p : U32) :
    exact_scale a p ⦃ r => scalePost (a.val * 2^p.val) r ⦄ := by
  unfold exact_scale exact_scale_loop
  apply loop.spec_decr_nat (fun (t : U128 × U32) => t.2.val)
    (fun t => t.1.val * 2^t.2.val = a.val * 2^p.val) _ _ _ ?_ rfl
  rintro ⟨c,k⟩ hk
  dsimp only at hk ⊢
  unfold exact_scale_loop.body
  have hz : (0#u32).val = 0 := by decide
  have hz' : (0#u128).val = 0 := by decide
  have h2 : (2#u128).val = 2 := by decide
  have h1 : (1#u32).val = 1 := by decide
  have hh : (170141183460469231731687303715884105727#u128).val = 170141183460469231731687303715884105727 := by decide
  split
  next h =>
    have hp : 0 < k.val := by scalar_tac
    have he : k.val = (k.val - 1) + 1 := by omega
    have hf : c.val * 2^k.val = (c.val*2)*2^(k.val-1) := by
      conv_lhs => rw [he,Nat.pow_succ]
      ac_rfl
    split
    next hn =>
      split
      next ho =>
        have ht : 170141183460469231731687303715884105727 < c.val := by simpa [hh] using ho
        have hn : U128.max < c.val * 2 := by rw [U128.max_eq]; omega
        have hp' : c.val * 2 ≤ (c.val*2)*2^(k.val-1) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        simp only [WP.spec_ok,scalePost]
        rw [← hk,hf]
        omega
      next ho =>
        have ht : c.val ≤ 170141183460469231731687303715884105727 := Nat.le_of_not_gt (show ¬ 170141183460469231731687303715884105727 < c.val from ho)
        apply WP.spec_bind (U128.mul_spec (x:=c) (y:=2#u128) (by rw [h2,U128.max_eq]; omega))
        intro v hv
        apply WP.spec_bind (U32.sub_spec (x:=k) (y:=1#u32) (by omega))
        intro next hnext
        simp only [WP.spec_ok]
        refine ⟨?_,by omega⟩
        rw [hv,h2,hnext.1,h1,← hf,hk]
    next hn =>
      have hc : c.val = 0 := by simpa using hn
      simp only [WP.spec_ok,scalePost]
      rw [← hk,hc,Nat.zero_mul]
  next h =>
    have hp : k.val = 0 := by simpa using h
    simp only [WP.spec_ok,scalePost]
    rw [← hk,hp,Nat.pow_zero,Nat.mul_one]

def compareCode (a b : Nat) : Nat := if a < b then 0 else if a = b then 1 else 2

theorem compareCode_scale (a b k : Nat) (hk : 0 < k) :
    compareCode (a*k) (b*k) = compareCode a b := by
  simp [compareCode,Nat.mul_lt_mul_right hk,Nat.mul_right_cancel_iff hk]

theorem scale_factor (a p q : Nat) (h : q ≤ p) :
    a * 2^p = (a * 2^(p-q))*2^q := by
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel h]

/-- Exact comparison for arbitrary exponents and all unsigned coefficients,
    even when the aligned product is too wide for a machine word. -/
theorem compare_scaled_spec (a : U128) (p : U32) (b : U128) (q : U32) :
    compare_scaled a p b q ⦃ r => r.val = compareCode (a.val*2^p.val) (b.val*2^q.val) ⦄ := by
  unfold compare_scaled
  split
  next h =>
    have hq : q.val ≤ p.val := h
    apply WP.spec_bind (U32.sub_spec hq)
    intro d hd
    apply WP.spec_bind (exact_scale_spec a d)
    intro o ho
    rw [hd.1] at ho
    rw [scale_factor a.val p.val q.val hq,compareCode_scale _ _ _ (Nat.pow_pos (by decide))]
    cases o with
    | none =>
      have hb := U128.le_max b
      simp only [scalePost,U128.max_eq] at ho
      simp [compareCode,show ¬ a.val*2^(p.val-q.val) < b.val by omega,show a.val*2^(p.val-q.val) ≠ b.val by omega]
    | some v =>
      simp only [scalePost] at ho
      rw [← ho]
      dsimp only
      split
      next hlt => simp [compareCode,show v.val < b.val from hlt]
      next hlt =>
        split
        next he => simp [compareCode,congrArg (fun w : U128 => w.val) he]
        next he =>
          have hne : v.val ≠ b.val := by intro hh; apply he; scalar_tac
          simp [compareCode,show ¬ v.val < b.val from hlt,hne]
  next h =>
    have hp : p.val ≤ q.val := by scalar_tac
    apply WP.spec_bind (U32.sub_spec hp)
    intro d hd
    apply WP.spec_bind (exact_scale_spec b d)
    intro o ho
    rw [hd.1] at ho
    rw [scale_factor b.val q.val p.val hp,compareCode_scale _ _ _ (Nat.pow_pos (by decide))]
    cases o with
    | none =>
      have ha := U128.le_max a
      simp only [scalePost,U128.max_eq] at ho
      simp [compareCode,show a.val < b.val*2^(q.val-p.val) by omega]
    | some v =>
      simp only [scalePost] at ho
      rw [← ho]
      dsimp only
      split
      next hlt => simp [compareCode,show a.val < v.val from hlt]
      next hlt =>
        split
        next he => simp [compareCode,congrArg (fun w : U128 => w.val) he]
        next he =>
          have hne : a.val ≠ v.val := by intro hh; apply he; scalar_tac
          simp [compareCode,show ¬ a.val < v.val from hlt,hne]

theorem compareCode_lt (a b : Nat) : compareCode a b = 0 ↔ a < b := by
  unfold compareCode
  split <;> simp_all; split <;> simp_all

theorem compareCode_eq (a b : Nat) : compareCode a b = 1 ↔ a = b := by
  unfold compareCode
  split <;> simp_all; omega

theorem compareCode_gt (a b : Nat) : compareCode a b = 2 ↔ b < a := by
  unfold compareCode
  split <;> simp_all; omega

end AxiomADResearch.NativeBinary64Scale
