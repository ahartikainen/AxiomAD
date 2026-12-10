import RoundedEndpointExtraction
import RoundedWordOrder

namespace AxiomADResearch.NativeRoundedEndpointProof
open Aeneas Aeneas.Std Result native_guards
open RoundedWordOrder
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem sign_result : rounded_ssa.SIGN = ok 9223372036854775808#u64 := by
  unfold rounded_ssa.SIGN
  rfl

theorem key_spec (w : U64) : rounded_ssa.order_key w ⦃ r => r.bv = orderKey w.bv ⦄ := by
  unfold rounded_ssa.order_key
  rw [sign_result]
  simp only [lift, bind_tc_ok]
  unfold orderKey
  split
  next h =>
    rw [WP.spec_ok]
    have hb : w.bv &&& 0x8000000000000000#64 ≠ 0#64 := by
      intro he
      exact (bne_iff_ne.mp h) (U64.bv_eq_imp_eq _ _ he)
    rw [ite_eq_left hb]
    rfl
  next h =>
    rw [WP.spec_ok]
    have hb : ¬ (w.bv &&& 0x8000000000000000#64 ≠ 0#64) := by
      intro hb
      apply h
      apply bne_iff_ne.mpr
      intro he
      exact hb (congrArg (fun z : U64 => z.bv) he)
    rw [ite_eq_right hb]
    rfl

theorem min_spec (a b : U64) : rounded_ssa.min_word a b ⦃ r => r.bv = minWord a.bv b.bv ⦄ := by
  unfold rounded_ssa.min_word
  apply WP.spec_bind (key_spec a)
  intro x hx
  apply WP.spec_bind (key_spec b)
  intro y hy
  have he : x ≤ y ↔ orderKey a.bv ≤ orderKey b.bv := by
    rw [UScalar.le_equiv,BitVec.le_def,←hx,←hy,UScalar.bv_toNat,UScalar.bv_toNat]
  unfold minWord
  split
  next h => simp [WP.spec_ok,he.mp h]
  next h => simp [WP.spec_ok,show ¬ orderKey a.bv≤orderKey b.bv from fun hb=>h (he.mpr hb)]

theorem max_spec (a b : U64) : rounded_ssa.max_word a b ⦃ r => r.bv = maxWord a.bv b.bv ⦄ := by
  unfold rounded_ssa.max_word
  apply WP.spec_bind (key_spec a)
  intro x hx
  apply WP.spec_bind (key_spec b)
  intro y hy
  have he : y ≤ x ↔ orderKey b.bv ≤ orderKey a.bv := by
    rw [UScalar.le_equiv,BitVec.le_def,←hx,←hy,UScalar.bv_toNat,UScalar.bv_toNat]
  unfold maxWord
  split
  next h => simp [WP.spec_ok,show orderKey b.bv≤orderKey a.bv from he.mp h]
  next h => simp [WP.spec_ok,show ¬ orderKey b.bv≤orderKey a.bv from fun hb=>h (he.mpr hb)]

theorem finite_guard (w : U64) : finite_word w ⦃ r => r = decide (finite w.bv) ⦄ := by
  unfold finite_word
  apply WP.spec_bind (U64.div_spec w (y:=4503599627370496#u64) (by decide))
  intro q hq
  apply WP.spec_bind (U64.rem_spec q (y:=2048#u64) (by decide))
  intro z hz
  have h : z.val=w.val / 4503599627370496 % 2048 := by simpa [hq] using hz
  apply (WP.spec_ok _).mpr
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne,decide_eq_true_eq]
  simp only [ne_eq, UScalar.eq_equiv, h]
  simp only [finite,finiteNat,sign,infinity]
  rw [UScalar.bv_toNat]
  change w.val / 4503599627370496 % 2048 ≠ 2047 ↔ w.val % 9223372036854775808 < 9218868437227405312
  omega

theorem finite_spec (w : U64) : rounded_ssa.finite w ⦃ r => r=if finite w.bv then some w else none ⦄ := by
  unfold rounded_ssa.finite
  apply WP.spec_bind (finite_guard w)
  intro b hb
  subst b
  by_cases h : finiteNat w.val <;> simp [h,WP.spec_ok]

private theorem zero_test (w : U64) : w &&& ~~~9223372036854775808#u64 = 0#u64 ↔ w.val % sign=0 := by
  rw [U64.eq_equiv_bv_eq]
  change w.bv &&& 0x7fffffffffffffff#64=0#64 ↔ w.val%sign=0
  rw [←BitVec.toNat_inj,magnitude_mask,BitVec.toNat_zero]
  rfl

private theorem sign_test (w : U64) : (w &&& 9223372036854775808#u64 != 0#u64)=true ↔ sign≤w.val := by
  rw [bne_iff_ne]
  simp only [ne_eq,U64.eq_equiv_bv_eq]
  exact sign_mask w.bv

private theorem inc_bound (w : U64) (hf : finiteNat w.val) : w.val+(1#u64).val≤U64.max := by
  have hw := w.hBounds
  change w.val<18446744073709551616 at hw
  rw [U64.max_eq]
  change w.val+1≤18446744073709551615
  simp only [finiteNat,sign,infinity] at hf
  omega

private theorem dec_bound (w : U64) (hz : w.val%sign≠0) : (1#u64).val≤w.val := by
  change 1≤w.val
  simp only [sign] at hz
  omega

theorem down_spec (w : U64) : rounded_ssa.down w ⦃ r => r.map (fun q=>q.val) = downIndex w.val ⦄ := by
  unfold rounded_ssa.down
  apply WP.spec_bind (finite_spec w)
  intro o ho
  change o=(if finiteNat w.val then some w else none) at ho
  by_cases hf : finiteNat w.val
  · simp only [hf,ite_true] at ho
    subst o
    simp only [sign_result,lift,bind_tc_ok]
    unfold downIndex
    rw [ite_eq_left hf]
    split
    next h =>
      have hz := (zero_test w).mp h
      rw [ite_eq_left hz,WP.spec_ok]
      rfl
    next h =>
      have hz : w.val%sign≠0 := fun hh=>h ((zero_test w).mpr hh)
      rw [ite_eq_right hz]
      split
      next hsign =>
        rw [ite_eq_left ((sign_test w).mp hsign)]
        apply WP.spec_bind (U64.add_spec (x:=w) (y:=1#u64) (inc_bound w hf))
        intro q hq
        change q.val=w.val+1 at hq
        apply WP.spec_mono (finite_spec q)
        intro r hr
        change r=(if finiteNat q.val then some q else none) at hr
        subst r
        rw [hq]
        by_cases hfin : finiteNat (w.val+1) <;> simp [hfin,hq]
      next hsign =>
        have hs : ¬sign≤w.val := fun hh=>hsign ((sign_test w).mpr hh)
        rw [ite_eq_right hs]
        apply WP.spec_bind (U64.sub_spec (x:=w) (y:=1#u64) (dec_bound w hz))
        intro q hq
        rw [WP.spec_ok]
        exact congrArg some hq.1
  · simp only [hf,ite_false] at ho
    subst o
    simp [downIndex,hf,WP.spec_ok]

theorem up_spec (w : U64) : rounded_ssa.up w ⦃ r => r.map (fun q=>q.val) = upIndex w.val ⦄ := by
  unfold rounded_ssa.up
  apply WP.spec_bind (finite_spec w)
  intro o ho
  change o=(if finiteNat w.val then some w else none) at ho
  by_cases hf : finiteNat w.val
  · simp only [hf,ite_true] at ho
    subst o
    simp only [sign_result,lift,bind_tc_ok]
    unfold upIndex
    rw [ite_eq_left hf]
    split
    next h =>
      have hz := (zero_test w).mp h
      rw [ite_eq_left hz,WP.spec_ok]
      rfl
    next h =>
      have hz : w.val%sign≠0 := fun hh=>h ((zero_test w).mpr hh)
      rw [ite_eq_right hz]
      split
      next hsign =>
        rw [ite_eq_left ((sign_test w).mp hsign)]
        apply WP.spec_bind (U64.sub_spec (x:=w) (y:=1#u64) (dec_bound w hz))
        intro q hq
        rw [WP.spec_ok]
        exact congrArg some hq.1
      next hsign =>
        have hs : ¬sign≤w.val := fun hh=>hsign ((sign_test w).mpr hh)
        rw [ite_eq_right hs]
        apply WP.spec_bind (U64.add_spec (x:=w) (y:=1#u64) (inc_bound w hf))
        intro q hq
        change q.val=w.val+1 at hq
        apply WP.spec_mono (finite_spec q)
        intro r hr
        change r=(if finiteNat q.val then some q else none) at hr
        subst r
        rw [hq]
        by_cases hfin : finiteNat (w.val+1) <;> simp [hfin,hq]
  · simp only [hf,ite_false] at ho
    subst o
    simp [upIndex,hf,WP.spec_ok]

theorem down_complete (w : U64) : rounded_ssa.down w ⦃ r =>
    (r=none ↔ ¬finite w.bv ∨ rank w.bv=-(infinity : Int)+1) ∧
    ∀ q, r=some q → finite q.bv ∧ rank q.bv=rank w.bv-1 ⦄ := by
  apply WP.spec_mono (down_spec w)
  intro r hr
  constructor
  · cases r with
    | none => exact ⟨fun _=>(down_none _ w.hBounds).mp hr.symm,fun _=>rfl⟩
    | some q =>
      have h := down_adjacent w.val q.val w.hBounds hr.symm
      constructor
      · intro he; contradiction
      · intro he
        have hn := (down_none _ w.hBounds).mpr he
        rw [hn] at hr; contradiction
  · intro q hq
    subst r
    have h := down_adjacent w.val q.val w.hBounds hr.symm
    exact ⟨h.2.2.1,h.2.2.2⟩

theorem up_complete (w : U64) : rounded_ssa.up w ⦃ r =>
    (r=none ↔ ¬finite w.bv ∨ rank w.bv=(infinity : Int)-1) ∧
    ∀ q, r=some q → finite q.bv ∧ rank q.bv=rank w.bv+1 ⦄ := by
  apply WP.spec_mono (up_spec w)
  intro r hr
  constructor
  · cases r with
    | none => exact ⟨fun _=>(up_none _ w.hBounds).mp hr.symm,fun _=>rfl⟩
    | some q =>
      constructor
      · intro he; contradiction
      · intro he
        have hn := (up_none _ w.hBounds).mpr he
        rw [hn] at hr; contradiction
  · intro q hq
    subst r
    have h := up_adjacent w.val q.val w.hBounds hr.symm
    exact ⟨h.2.2.1,h.2.2.2⟩

end AxiomADResearch.NativeRoundedEndpointProof
