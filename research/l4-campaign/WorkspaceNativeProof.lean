import WorkspaceNative
import ExpansionLoops
open Aeneas Aeneas.Std Result ControlFlow workspace_native
open AxiomAD.L4Campaign.ExpansionLoops
namespace AxiomAD.L4Campaign.NativeWorkspace
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem limit_val : MAX_NODES.val = 1048576 := by simp [MAX_NODES]

theorem exponent_loop_spec (n : Usize) (hn : 0 < n.val) (hb : n.val ≤ 1048576) :
    count_word_loop n 0#u32 ⦃ e => e.val = n.val.log2 ⦄ := by
  have hl := count_exponent_bound n.val hn hb
  have ht := count_loop_terminates n.val hn
  unfold count_word_loop
  apply loop.spec_decr_nat (fun p : Usize × U32 => n.val.log2 - p.2.val)
    (fun p => p.1.val = halve n.val p.2.val ∧ p.2.val ≤ n.val.log2) _ _ _ ?_ ?_
  · rintro ⟨m,e⟩ ⟨hm,he⟩
    dsimp only at hm he ⊢
    unfold count_word_loop.body
    split
    next h =>
      have hgt : 1 < m.val := by scalar_tac
      have he' : e.val < n.val.log2 := by
        by_contra hh
        have eq : e.val = n.val.log2 := by omega
        rw [hm,eq,ht.1] at hgt
        omega
      apply WP.spec_bind (Usize.div_spec m (y := 2#usize) (by scalar_tac))
      intro m' hm'
      apply WP.spec_bind (U32.add_spec (x := e) (y := 1#u32) (by scalar_tac))
      intro e' he''
      have hme : m'.val = m.val / 2 := by simpa using hm'
      have hee : e'.val = e.val + 1 := by simpa using he''
      apply (WP.spec_ok _).mpr
      dsimp only
      refine ⟨⟨?_, by omega⟩, by omega⟩
      rw [hee, halve, ← hm, hme]
    next h =>
      have hle : m.val ≤ 1 := by scalar_tac
      apply (WP.spec_ok _).mpr
      dsimp only
      by_contra hh
      have he' : e.val < n.val.log2 := by omega
      have := ht.2 e.val he'
      omega
  · simp [halve]

def countPost (n : Nat) (o : Option U64) : Prop :=
  match o with
  | none => n = 0 ∨ 1048576 < n
  | some w => 0 < n ∧ n ≤ 1048576 ∧ w.val = countBits n n.log2

theorem count_word_spec (n : Usize) : count_word n ⦃ o => countPost n.val o ⦄ := by
  unfold count_word
  split
  next h => simp [countPost,h]
  next hn =>
    split
    next h => simp [countPost,← limit_val]; scalar_tac
    next h =>
      have hn' : 0 < n.val := by scalar_tac
      have hb : n.val ≤ 1048576 := by rw [← limit_val]; scalar_tac
      have he := count_exponent_bound n.val hn' hb
      have hs := scaled_normalized n.val n.val.log2 (by omega) (Nat.log2_self_le (Nat.ne_of_gt hn')) (Nat.lt_log2_self (n := n.val))
      apply WP.spec_bind (exponent_loop_spec n hn' hb)
      intro e heq
      apply WP.spec_bind (UScalar.cast_inBounds_spec .U64 n (by rw [UScalar.max_UScalarTy_U64_eq,U64.max_eq]; omega))
      intro i hi
      apply WP.spec_bind (U32.sub_spec (x := 52#u32) (y := e) (by change e.val ≤ 52; omega))
      intro sh hsh
      have hsh' : sh.val = 52-n.val.log2 := by
        have h := hsh.1
        change sh.val = 52-e.val at h
        omega
      apply WP.spec_bind (U64.ShiftLeft_spec i sh (by omega))
      intro v hv
      have hv' : v.val = scaled n.val n.val.log2 := by
        rw [hv.1, hi, hsh', Nat.shiftLeft_eq]
        rw [U64.size_eq]
        change scaled n.val n.val.log2 % 18446744073709551616 = _
        exact Nat.mod_eq_of_lt (by omega)
      apply WP.spec_bind (U64.ShiftLeft_IScalar_spec 1#u64 52#i32 (by decide) (by decide))
      intro p hp
      have hp' : p.val = 2^52 := by simpa [U64.size_eq] using hp.1
      apply WP.spec_bind (U64.sub_spec (x := p) (y := 1#u64) (by change 1 ≤ p.val; omega))
      intro mask hm
      have hm' : mask.val = 2^52-1 := by
        have h := hm.1
        change mask.val = p.val-1 at h
        omega
      apply WP.spec_bind (UScalar.and_spec v mask)
      intro f hf
      have hf' : f.val = fraction n.val n.val.log2 := by
        have ht := congrArg BitVec.toNat hf.2
        simp only [UScalar.bv_toNat, BitVec.toNat_and] at ht
        rw [ht, hv', hm']
        simp [fraction, scaled, Nat.shiftLeft_eq]
      apply WP.spec_bind (UScalar.cast_inBounds_spec .U64 e (by rw [UScalar.max_UScalarTy_U64_eq,U64.max_eq]; omega))
      intro e64 he64
      apply WP.spec_bind (U64.add_spec (x := 1023#u64) (y := e64) (by rw [U64.max_eq]; change 1023+e64.val ≤ 18446744073709551615; omega))
      intro bias hbias
      have hbi : bias.val = 1023+n.val.log2 := by
        change bias.val = 1023+e64.val at hbias
        omega
      apply WP.spec_bind (U64.ShiftLeft_IScalar_spec bias 52#i32 (by decide) (by decide))
      intro exp hexp
      have hexp' : exp.val = (1023+n.val.log2) <<< 52 := by
        rw [hexp.1, hbi]
        rw [U64.size_eq]
        have h52 : (52#i32).toNat = 52 := by decide
        rw [h52]
        apply Nat.mod_eq_of_lt
        rw [Nat.shiftLeft_eq]
        omega
      apply WP.spec_bind (UScalar.or_spec exp f)
      intro w hw
      have hw' : w.val = countBits n.val n.val.log2 := by
        have ht := congrArg BitVec.toNat hw.2
        simp only [UScalar.bv_toNat, BitVec.toNat_or] at ht
        rw [ht,hexp',hf']
        rfl
      exact (WP.spec_ok _).mpr ⟨hn',hb,hw'⟩

theorem count_word_decoded (n : Usize) : count_word n ⦃ o =>
    match o with
    | none => n.val = 0 ∨ 1048576 < n.val
    | some w => 0 < n.val ∧ n.val ≤ 1048576 ∧ w.val < 2^63 ∧
        w.val / 2^52 = 1023+n.val.log2 ∧
        (2^52+w.val % 2^52)*2^n.val.log2 = n.val*2^52 ⦄ := by
  apply WP.spec_mono (count_word_spec n)
  intro o h
  cases o with
  | none => exact h
  | some w =>
    obtain ⟨hn,hb,hw⟩ := h
    have he := count_word_exact n.val hn hb
    dsimp only at he
    dsimp only
    rw [hw]
    exact ⟨hn,hb,he.2.1,he.2.2.1,he.2.2.2⟩

abbrev finiteSpec (w : U64) : Prop := w.val / 4503599627370496 % 2048 ≠ 2047

theorem finite_spec (word : U64) :
    seed_policy.finite word ⦃ r => r = decide (finiteSpec word) ⦄ := by
  unfold seed_policy.finite
  step as ⟨q,hq⟩
  step as ⟨r,hr⟩
  have hr' : r.val = word.val / 4503599627370496 % 2048 := by simpa [hq] using hr
  apply Bool.eq_iff_iff.mpr
  simp [bne_iff_ne, hr']

def maskPost (v d : U64) (active : Bool) (out : Option U64) : Prop :=
  match out with
  | none => ¬ (finiteSpec v ∧ finiteSpec d)
  | some w => finiteSpec v ∧ finiteSpec d ∧ w = (if active then d else 0#u64)

theorem mask_direction_spec (v d : U64) (active : Bool) :
    seed_policy.mask_direction v d active ⦃ out => maskPost v d active out ⦄ := by
  unfold seed_policy.mask_direction
  apply WP.spec_bind (finite_spec v)
  intro bv hv
  subst bv
  split
  next h =>
    have hv : finiteSpec v := of_decide_eq_true h
    apply WP.spec_bind (finite_spec d)
    intro bd hd
    subst bd
    split
    next h =>
      have hd : finiteSpec d := of_decide_eq_true h
      cases active <;> simp [maskPost, hv, hd]
    next h => simpa [maskPost, hv] using h
  next h => simp [maskPost, show ¬ finiteSpec v by simpa using h]

end AxiomAD.L4Campaign.NativeWorkspace

namespace AxiomAD.L4Campaign.NativeWorkspace
set_option autoImplicit false
abbrev InputVec := alloc.vec.Vec ActiveWord

def validAt (xs : Slice ActiveWord) (j : Nat) : Prop :=
  ∀ x, xs.val[j]? = some x → finiteSpec x.value ∧ finiteSpec x.direction

def maskedAt (xs : Slice ActiveWord) (active : Slice Bool) (j : Nat) : Option ActiveWord := do
  let x ← xs.val[j]?
  let a ← active.val[j]?
  some { x with direction := if a then x.direction else 0#u64 }

def maskAdmitted (xs : Slice ActiveWord) (active : Slice Bool) : Prop :=
  xs.length = active.length ∧ xs.length ≤ 1048576 ∧ ∀ j < xs.length, validAt xs j

def maskInputsPost (xs : Slice ActiveWord) (active : Slice Bool) (o : Option InputVec) : Prop :=
  match o with
  | none => ¬ maskAdmitted xs active
  | some ys => maskAdmitted xs active ∧ ys.length = xs.length ∧
      ∀ j < xs.length, ys.val[j]? = maskedAt xs active j

private theorem mask_loop_spec (xs : Slice ActiveWord) (active : Slice Bool)
    (hlen : xs.length = active.length) (hmax : xs.length ≤ 1048576) :
    mask_inputs_loop xs active (alloc.vec.Vec.new ActiveWord) 0#usize ⦃ o => maskInputsPost xs active o ⦄ := by
  unfold mask_inputs_loop
  apply loop.spec_decr_nat (fun p : InputVec × Usize => xs.length-p.2.val)
    (fun p => p.2.val ≤ xs.length ∧ p.1.length = p.2.val ∧
      ∀ j < p.2.val, validAt xs j ∧ p.1.val[j]? = maskedAt xs active j) _ _ _ ?_ ?_
  · rintro ⟨ys,i⟩ ⟨hi,hl,hprev⟩
    dsimp only at hi hl hprev ⊢
    change ys.val.length = i.val at hl
    unfold mask_inputs_loop.body
    dsimp only
    split
    next h =>
      have hb : i.val < xs.length := by scalar_tac
      have ha : i.val < active.length := by omega
      apply WP.spec_bind (Slice.index_usize_spec xs i hb)
      intro x hx
      apply WP.spec_bind (Slice.index_usize_spec active i ha)
      intro a hac
      have hxi : xs.val[i.val]? = some x := by rw [List.getElem?_eq_getElem hb, ← hx]
      have hai : active.val[i.val]? = some a := by rw [List.getElem?_eq_getElem ha, ← hac]
      apply WP.spec_bind (mask_direction_spec x.value x.direction a)
      intro o ho
      cases o with
      | none =>
        apply (WP.spec_ok _).mpr
        intro hadm
        exact ho (hadm.2.2 i.val hb x hxi)
      | some direction =>
        let z : ActiveWord := {x with direction := direction}
        apply WP.spec_bind (alloc.vec.Vec.push_spec ys z (by scalar_tac))
        intro ys' hy
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        intro i' hi'
        have hnext : i'.val = i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_,?_⟩,by omega⟩
        · change ys'.val.length = i'.val
          rw [hy,List.length_append,List.length_singleton,show ys.val.length = i.val from hl,hnext]
        · intro j hj
          by_cases hj' : j < i.val
          · have hp := hprev j hj'
            refine ⟨hp.1,?_⟩
            rw [hy,List.getElem?_append_left (by omega : j < ys.val.length)]
            exact hp.2
          · have hj'' : j = i.val := by omega
            subst j
            refine ⟨?_,?_⟩
            · intro y hy'; rw [hxi] at hy'; cases hy'; exact ⟨ho.1,ho.2.1⟩
            · rw [hy,List.getElem?_append_right (by omega : ys.val.length ≤ i.val)]
              rw [show i.val-ys.val.length = 0 by omega]
              simp [maskedAt,hxi,hai,z,ho.2.2]
    next h =>
      have he : i.val = xs.length := by scalar_tac
      apply (WP.spec_ok _).mpr
      refine ⟨⟨hlen,hmax,?_⟩,hl.trans he,?_⟩
      · intro j hj; exact (hprev j (by omega)).1
      · intro j hj; exact (hprev j (by omega)).2
  · exact ⟨Nat.zero_le _,rfl,by intro j hj; scalar_tac⟩

theorem mask_inputs_spec (xs : Slice ActiveWord) (active : Slice Bool) :
    mask_inputs xs active ⦃ o => maskInputsPost xs active o ⦄ := by
  unfold mask_inputs
  dsimp only
  split
  next h =>
    apply (WP.spec_ok _).mpr
    intro ha
    have he := ha.1
    scalar_tac
  next h =>
    have he : xs.length = active.length := by scalar_tac
    split
    next h =>
      apply (WP.spec_ok _).mpr
      intro ha
      have hh := ha.2.1
      rw [← limit_val] at hh
      scalar_tac
    next h =>
      have hm : xs.length ≤ 1048576 := by rw [← limit_val]; scalar_tac
      exact mask_loop_spec xs active he hm

end AxiomAD.L4Campaign.NativeWorkspace

namespace AxiomAD.L4Campaign.NativeWorkspace
set_option autoImplicit false
abbrev VecT := alloc.vec.Vec

def projectedAt {T : Type} (active : Slice Bool) (orig : VecT T) (zero : T) (j : Nat) : Option T :=
  match active.val[j]? with
  | some false => (orig.val[j]?).map (fun _ => zero)
  | _ => orig.val[j]?

def projectionAdmitted {T : Type} (active : Slice Bool) (orig : VecT T) : Prop :=
  active.length ≤ orig.length ∧ orig.length ≤ 1048576

def projectionPost {T : Type} (active : Slice Bool) (orig : VecT T) (zero : T) (out : Option (VecT T)) : Prop :=
  match out with
  | none => ¬ projectionAdmitted active orig
  | some ys => projectionAdmitted active orig ∧ ys.length = orig.length ∧
      ∀ j, ys.val[j]? = projectedAt active orig zero j

private theorem project_step {T : Type} (active : Slice Bool) (orig ys : VecT T) (zero : T)
    (i : Usize) (a : Bool) (ha : active.val[i.val]? = some a) (hb : i.val < orig.length)
    (hl : ys.length = orig.length)
    (hp : ∀ j, ys.val[j]? = if j < i.val then projectedAt active orig zero j else orig.val[j]?) :
    let next := if a then ys else ys.set i zero
    next.length = orig.length ∧ ∀ j, next.val[j]? =
      if j < i.val+1 then projectedAt active orig zero j else orig.val[j]? := by
  dsimp only
  have hb' : i.val < orig.val.length := hb
  have hby : i.val < ys.val.length := by change ys.val.length = orig.val.length at hl; omega
  cases a with
  | true =>
    simp only [ite_true]
    refine ⟨hl,?_⟩
    intro j
    by_cases hj : j = i.val
    · subst j
      rw [hp,ite_eq_right (by omega),ite_eq_left (by omega)]
      simp [projectedAt,ha]
    · rw [hp]
      by_cases hlt : j < i.val
      · rw [ite_eq_left hlt,ite_eq_left (by omega)]
      · rw [ite_eq_right hlt,ite_eq_right (by omega)]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨by simpa using hl,?_⟩
    intro j
    rw [alloc.vec.Vec.set_val_eq]
    by_cases hj : j = i.val
    · subst j
      rw [List.getElem?_set_self hby,ite_eq_left (by omega)]
      simp [projectedAt,ha,List.getElem?_eq_getElem hb']
    · rw [List.getElem?_set_ne (Ne.symm hj),hp]
      by_cases hlt : j < i.val
      · rw [ite_eq_left hlt,ite_eq_left (by omega)]
      · rw [ite_eq_right hlt,ite_eq_right (by omega)]

private theorem projection_loop_spec {T : Type} (active : Slice Bool) (orig : VecT T) (zero : T)
    (ha : projectionAdmitted active orig) :
    project_inactive_loop active orig zero 0#usize ⦃ ys => ys.length = orig.length ∧
      ∀ j, ys.val[j]? = projectedAt active orig zero j ⦄ := by
  unfold project_inactive_loop
  apply loop.spec_decr_nat (fun p : VecT T × Usize => active.length-p.2.val)
    (fun p => p.2.val ≤ active.length ∧ p.1.length = orig.length ∧
      ∀ j, p.1.val[j]? = if j < p.2.val then projectedAt active orig zero j else orig.val[j]?) _ _ _ ?_ ?_
  · rintro ⟨ys,i⟩ ⟨hi,hl,hp⟩
    dsimp only at hi hl hp ⊢
    unfold project_inactive_loop.body
    dsimp only
    split
    next h =>
      have hb : i.val < active.length := by scalar_tac
      have hob : i.val < orig.length := by have := ha.1; omega
      have hyb : i.val < ys.length := by omega
      apply WP.spec_bind (Slice.index_usize_spec active i hb)
      intro a hac
      have hai : active.val[i.val]? = some a := by rw [List.getElem?_eq_getElem hb, ← hac]
      have hstep : (if a then ok ys else do
          let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) ys i
          ok (back zero)) ⦃ v => v = if a then ys else ys.set i zero ⦄ := by
        cases a with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          rw [alloc.vec.Vec.index_mut_slice_index]
          apply WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec ys i hyb)
          intro p he
          exact (WP.spec_ok _).mpr (by rw [he.2])
      apply WP.spec_bind hstep
      intro next hn
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      intro i' hi'
      have he : i'.val = i.val+1 := by scalar_tac
      have hs := project_step active orig ys zero i a hai hob hl hp
      apply (WP.spec_ok _).mpr
      dsimp only
      refine ⟨⟨by omega,?_,?_⟩,by omega⟩
      · rw [hn]; exact hs.1
      · intro j; rw [hn,he]; exact hs.2 j
    next h =>
      have he : i.val = active.length := by scalar_tac
      apply (WP.spec_ok _).mpr
      refine ⟨hl,?_⟩
      intro j
      rw [hp,he]
      split
      next => rfl
      next hj =>
        have hz : active.val[j]? = none := List.getElem?_eq_none (by change active.length ≤ j; omega)
        simp [projectedAt,hz]
  · refine ⟨Nat.zero_le _,rfl,?_⟩
    intro j; simp

theorem project_inactive_spec {T : Type} (copy : core.marker.Copy T)
    (active : Slice Bool) (orig : VecT T) (zero : T) :
    project_inactive copy active orig zero ⦃ o => projectionPost active orig zero o ⦄ := by
  unfold project_inactive
  dsimp only
  split
  next h =>
    apply (WP.spec_ok _).mpr
    intro ha
    have := ha.1
    scalar_tac
  next h =>
    have he : active.length ≤ orig.length := by scalar_tac
    split
    next h =>
      apply (WP.spec_ok _).mpr
      intro ha
      have hh := ha.2
      rw [← limit_val] at hh
      scalar_tac
    next h =>
      have hm : orig.length ≤ 1048576 := by rw [← limit_val]; scalar_tac
      have ha : projectionAdmitted active orig := ⟨he,hm⟩
      apply WP.spec_bind (projection_loop_spec active orig zero ha)
      intro ys hy
      exact (WP.spec_ok _).mpr ⟨ha,hy⟩

end AxiomAD.L4Campaign.NativeWorkspace

namespace AxiomAD.L4Campaign.NativeWorkspace
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev PrefixResult := VecT Instruction × VecT Usize × Usize

def decodeOp : Instruction → Option Op
  | .Add a b => some (.add a.val b.val)
  | .Mul a b => some (.mul a.val b.val)
  | _ => none

noncomputable def prefixOut (inputs : Nat) (cumulative : Bool) : Nat → List Nat
  | 0 => if cumulative then [0] else []
  | k+1 => prefixOut inputs cumulative k ++ (if cumulative then [prefixAcc inputs (k+1)] else [])

private theorem prefix_out_length (inputs : Nat) (cumulative : Bool) (k : Nat) :
    (prefixOut inputs cumulative k).length = if cumulative then k+1 else 0 := by
  induction k with
  | zero => cases cumulative <;> rfl
  | succ k ih => cases cumulative <;> simp [prefixOut,ih]

def prefixAdmitted (n inputs : Nat) : Prop := 0 < n ∧ n ≤ inputs ∧ inputs+n-1 ≤ 1048576

def prefixMatches (inputs k : Nat) (product cumulative : Bool) (r : PrefixResult) : Prop :=
  r.1.val.map decodeOp = (prefixCode inputs product k).map some ∧
  r.2.1.val.map (fun x : Usize => x.val) = prefixOut inputs cumulative k ∧
  r.2.2.val = prefixAcc inputs k

def prefixPost (n inputs : Nat) (product cumulative : Bool) (r : Option PrefixResult) : Prop :=
  match r with
  | none => ¬ prefixAdmitted n inputs
  | some r => prefixAdmitted n inputs ∧ prefixMatches inputs (n-1) product cumulative r

private theorem prefix_loop_spec (n inputs : Usize) (product cumulative : Bool) (outputs : VecT Usize)
    (ha : prefixAdmitted n.val inputs.val) (ho : outputs.val.map (fun x : Usize => x.val) = prefixOut inputs.val cumulative 0) :
    reduction_prefix_loop n inputs product cumulative (alloc.vec.Vec.new Instruction) outputs 0#usize 1#usize ⦃ r =>
      prefixMatches inputs.val (n.val-1) product cumulative r ⦄ := by
  obtain ⟨hn,hin,hcap⟩ := ha
  unfold reduction_prefix_loop
  apply loop.spec_decr_nat (fun p : VecT Instruction × VecT Usize × Usize × Usize => n.val-p.2.2.2.val)
    (fun p => 1 ≤ p.2.2.2.val ∧ p.2.2.2.val ≤ n.val ∧
      prefixMatches inputs.val (p.2.2.2.val-1) product cumulative (p.1,p.2.1,p.2.2.1)) _ _ _ ?_ ?_
  · rintro ⟨code,outs,acc,i⟩ ⟨hip,hi,hm⟩
    dsimp only at hip hi hm ⊢
    obtain ⟨hc,ho,hacc⟩ := hm
    change code.val.map decodeOp = _ at hc
    change outs.val.map (fun x : Usize => x.val) = _ at ho
    change acc.val = _ at hacc
    unfold reduction_prefix_loop.body
    split
    next h =>
      have hb : i.val < n.val := by scalar_tac
      have hcl : code.val.length = i.val-1 := by
        have hh := congrArg List.length hc
        simpa [prefix_code_length] using hh
      have hol : outs.val.length = if cumulative then i.val else 0 := by
        have hh := congrArg List.length ho
        simp [prefix_out_length,show i.val-1+1=i.val by omega] at hh
        exact hh
      have hop : (if product then ok (Instruction.Mul acc i) else ok (Instruction.Add acc i)) ⦃ op =>
          op = if product then Instruction.Mul acc i else Instruction.Add acc i ⦄ := by cases product <;> simp
      apply WP.spec_bind hop
      intro op hop'
      apply WP.spec_bind (alloc.vec.Vec.push_spec code op (by scalar_tac))
      intro code' hcode
      apply WP.spec_bind (Usize.add_spec (x := inputs) (y := i) (by scalar_tac))
      intro total ht
      apply WP.spec_bind (Usize.sub_spec (x := total) (y := 1#usize) (by scalar_tac))
      intro acc' hnew
      have hacc' : acc'.val = prefixAcc inputs.val i.val := by
        have hh : acc'.val = inputs.val+i.val-1 := by scalar_tac
        simp [prefixAcc,show i.val ≠ 0 by omega,hh]
      have houts : (if cumulative then alloc.vec.Vec.push outs acc' else ok outs) ⦃ v =>
          v.val = outs.val ++ (if cumulative then [acc'] else []) ⦄ := by
        cases cumulative with
        | false => simp
        | true =>
          simp only [ite_true]
          apply alloc.vec.Vec.push_spec
          simp at hol
          scalar_tac
      apply WP.spec_bind houts
      intro outs' hout
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      intro i' hi'
      have hnext : i'.val = i.val+1 := by scalar_tac
      apply (WP.spec_ok _).mpr
      dsimp only
      refine ⟨⟨by omega,by omega,?_⟩,by omega⟩
      unfold prefixMatches
      dsimp only
      rw [show i'.val-1=i.val by omega,show i.val=(i.val-1)+1 by omega]
      refine ⟨?_,?_,?_⟩
      · rw [hcode,List.map_append,hc,prefixCode,List.map_append]
        cases product <;> simp [hop',decodeOp,hacc,show i.val-1+1=i.val by omega]
      · rw [hout,List.map_append,ho,prefixOut]
        cases cumulative <;> simp [hacc',show i.val-1+1=i.val by omega]
      · simpa [show i.val-1+1=i.val by omega] using hacc'
    next h =>
      have he : i.val=n.val := by scalar_tac
      apply (WP.spec_ok _).mpr
      rw [← he]
      exact ⟨hc,ho,hacc⟩
  · refine ⟨by scalar_tac,by scalar_tac,?_⟩
    change prefixMatches inputs.val 0 product cumulative (alloc.vec.Vec.new Instruction,outputs,0#usize)
    exact ⟨rfl,ho,rfl⟩

theorem reduction_prefix_spec (n inputs : Usize) (product cumulative : Bool) :
    reduction_prefix n inputs product cumulative ⦃ r => prefixPost n.val inputs.val product cumulative r ⦄ := by
  unfold reduction_prefix
  split
  next h => simp [prefixPost,prefixAdmitted,h]
  next h =>
    have hn : 0 < n.val := by scalar_tac
    split
    next h => simp [prefixPost,prefixAdmitted]; scalar_tac
    next h =>
      have hin : n.val ≤ inputs.val := by scalar_tac
      split
      next h =>
        apply (WP.spec_ok _).mpr
        intro ha
        have hh := ha.2.2
        rw [← limit_val] at hh
        scalar_tac
      next h =>
        have hcap : inputs.val ≤ 1048576 := by rw [← limit_val]; scalar_tac
        apply WP.spec_bind (Usize.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
        intro a ha
        apply WP.spec_bind (Usize.sub_spec (x := MAX_NODES) (y := inputs) (by scalar_tac))
        intro b hb
        split
        next h =>
          apply (WP.spec_ok _).mpr
          intro hx
          have hh := hx.2.2
          rw [← limit_val] at hh
          scalar_tac
        next h =>
          have hlim : inputs.val+n.val-1 ≤ 1048576 := by rw [← limit_val]; scalar_tac
          have hadm : prefixAdmitted n.val inputs.val := ⟨hn,hin,hlim⟩
          have hout : (if cumulative then alloc.vec.Vec.push (alloc.vec.Vec.new Usize) 0#usize else ok (alloc.vec.Vec.new Usize)) ⦃ o =>
              o.val.map (fun x : Usize => x.val) = prefixOut inputs.val cumulative 0 ⦄ := by
            cases cumulative with
            | false => simp [prefixOut]
            | true =>
              simp only [ite_true]
              apply WP.spec_mono (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) 0#usize (by change 0 < Usize.max; scalar_tac))
              intro o ho
              rw [ho]
              rfl
          apply WP.spec_bind hout
          intro outs houts
          apply WP.spec_bind (prefix_loop_spec n inputs product cumulative outs hadm houts)
          intro r hr
          exact (WP.spec_ok _).mpr ⟨hadm,hr⟩

end AxiomAD.L4Campaign.NativeWorkspace
