import StructuredSelection
open Aeneas Aeneas.Std Result ControlFlow structured_selection

namespace AxiomAD.L4Campaign.StructuredSelection
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem limit_val : LIMIT.val = 1048576 := by simp [LIMIT]

-- The reference uses quantification over positions, not the native scan.
def strictMin (keys : List U64) (n b : Nat) (v : U64) : Prop :=
  ∀ j w, j < n → j ≠ b → keys[j]? = some w → v.val < w.val

def uniqueMin (keys : List U64) (n b : Nat) : Prop :=
  b < n ∧ ∃ v, keys[b]? = some v ∧ strictMin keys n b v

def admitted (keys : List U64) : Prop :=
  0 < keys.length ∧ keys.length ≤ 1048576

def selectionPost (keys : List U64) (out : Option Usize) : Prop :=
  match out with
  | none => ¬ (admitted keys ∧ ∃ b, uniqueMin keys keys.length b)
  | some b => admitted keys ∧ uniqueMin keys keys.length b.val

def prefixMin (keys : List U64) (n b : Nat) (v : U64) (tied : Bool) : Prop :=
  b < n ∧ keys[b]? = some v ∧
  (∀ j w, j < n → keys[j]? = some w → v.val ≤ w.val) ∧
  (tied = false ↔ strictMin keys n b v)

private theorem initial (keys : List U64) (v : U64) (h : keys[0]? = some v) :
    prefixMin keys 1 0 v false := by
  refine ⟨by omega,h,?_,?_⟩
  · intro j w hj hw
    have he : j = 0 := by omega
    subst j
    rw [h] at hw
    have e := Option.some.inj hw
    subst w
    exact le_rfl
  · constructor
    · intro _ j w hj hne _
      omega
    · intro _
      rfl

private theorem smaller (keys : List U64) (i b : Nat) (v k : U64) (tied : Bool)
    (hp : prefixMin keys i b v tied) (hk : keys[i]? = some k) (hlt : k.val < v.val) :
    prefixMin keys (i+1) i k false := by
  obtain ⟨_,_,hmin,_⟩ := hp
  refine ⟨by omega,hk,?_,?_⟩
  · intro j w hj hw
    by_cases hji : j = i
    · subst j
      rw [hk] at hw
      have he := Option.some.inj hw
      subst w
      exact le_rfl
    · have h := hmin j w (by omega) hw
      omega
  · constructor
    · intro _ j w hj hne hw
      have h := hmin j w (by omega) hw
      omega
    · intro _
      rfl

private theorem equal (keys : List U64) (i b : Nat) (v k : U64) (tied : Bool)
    (hp : prefixMin keys i b v tied) (hk : keys[i]? = some k) (heq : k.val = v.val) :
    prefixMin keys (i+1) b v true := by
  obtain ⟨hb,hget,hmin,_⟩ := hp
  refine ⟨by omega,hget,?_,?_⟩
  · intro j w hj hw
    by_cases hji : j = i
    · subst j
      rw [hk] at hw
      have he := Option.some.inj hw
      subst w
      omega
    · exact hmin j w (by omega) hw
  · constructor
    · intro h
      cases h
    · intro h
      have hh := h i k (by omega) (by omega) hk
      omega

private theorem greater (keys : List U64) (i b : Nat) (v k : U64) (tied : Bool)
    (hp : prefixMin keys i b v tied) (hk : keys[i]? = some k) (hlt : v.val < k.val) :
    prefixMin keys (i+1) b v tied := by
  obtain ⟨hb,hget,hmin,ht⟩ := hp
  refine ⟨by omega,hget,?_,?_⟩
  · intro j w hj hw
    by_cases hji : j = i
    · subst j
      rw [hk] at hw
      have he := Option.some.inj hw
      subst w
      omega
    · exact hmin j w (by omega) hw
  · constructor
    · intro h j w hj hne hw
      by_cases hji : j = i
      · subst j
        rw [hk] at hw
        have he := Option.some.inj hw
        subst w
        exact hlt
      · exact ht.mp h j w (by omega) hne hw
    · intro h
      apply ht.mpr
      intro j w hj hne hw
      exact h j w (by omega) hne hw

private theorem finish (keys : List U64) (n b : Nat) (v : U64) (tied : Bool)
    (hp : prefixMin keys n b v tied) :
    (tied = false → uniqueMin keys n b) ∧ (tied = true → ¬ ∃ j, uniqueMin keys n j) := by
  obtain ⟨hb,hget,hmin,ht⟩ := hp
  refine ⟨fun h => ⟨hb,v,hget,ht.mp h⟩,?_⟩
  intro htrue ⟨j,hj,w,hw,hstrict⟩
  have he : j = b := by
    by_contra hn
    have h1 := hstrict b v hb (Ne.symm hn) hget
    have h2 := hmin j w hj hw
    omega
  subst j
  rw [hget] at hw
  have hw' := Option.some.inj hw
  subst w
  have hf := ht.mpr hstrict
  rw [htrue] at hf
  cases hf

private theorem scan (keys : Slice U64) (v : U64) (h0 : keys.val[0]? = some v)
    (hn : 0 < keys.length) (hmax : keys.length ≤ 1048576) :
    unique_min_key_loop keys 0#usize v false 1#usize ⦃ r =>
      (r.2 = false → uniqueMin keys.val keys.length r.1.val) ∧
      (r.2 = true → ¬ ∃ j, uniqueMin keys.val keys.length j) ⦄ := by
  unfold unique_min_key_loop
  apply loop.spec_decr_nat (fun p : Usize × U64 × Bool × Usize => keys.length-p.2.2.2.val)
    (fun p => p.2.2.2.val ≤ keys.length ∧ prefixMin keys.val p.2.2.2.val p.1.val p.2.1 p.2.2.1) _ _ _ ?_ ?_
  · rintro ⟨best,value,tied,i⟩ ⟨hi,hp⟩
    dsimp only at hi hp ⊢
    unfold unique_min_key_loop.body
    dsimp only
    split
    next h =>
      have hb : i.val < keys.length := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec keys i hb)
      intro key hk
      have hki : keys.val[i.val]? = some key := by rw [List.getElem?_eq_getElem hb,← hk]
      split
      next hlt =>
        have hlt' : key.val < value.val := by scalar_tac
        simp only [bind_ok]
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        intro i' hi'
        have he : i'.val = i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_⟩,by omega⟩
        rw [he]
        exact smaller keys.val i.val best.val value key tied hp hki hlt'
      next hlt =>
        split
        next heq =>
          have heq' : key.val = value.val := by rw [heq]
          simp only [bind_ok]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          intro i' hi'
          have he : i'.val = i.val+1 := by scalar_tac
          apply (WP.spec_ok _).mpr
          dsimp only
          refine ⟨⟨by omega,?_⟩,by omega⟩
          rw [he]
          exact equal keys.val i.val best.val value key tied hp hki heq'
        next hne =>
          have hgt : value.val < key.val := by scalar_tac
          simp only [bind_ok]
          apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          intro i' hi'
          have he : i'.val = i.val+1 := by scalar_tac
          apply (WP.spec_ok _).mpr
          dsimp only
          refine ⟨⟨by omega,?_⟩,by omega⟩
          rw [he]
          exact greater keys.val i.val best.val value key tied hp hki hgt
    next h =>
      have he : i.val = keys.length := by scalar_tac
      apply (WP.spec_ok _).mpr
      rw [← he]
      exact finish keys.val i.val best.val value tied hp
  · refine ⟨by scalar_tac,?_⟩
    exact initial keys.val v h0

theorem unique_min_key_spec (keys : Slice U64) :
    unique_min_key keys ⦃ out => selectionPost keys.val out ⦄ := by
  unfold unique_min_key
  apply WP.spec_bind (core.slice.Slice.is_empty_spec keys)
  intro empty hempty
  split
  next h =>
    apply (WP.spec_ok _).mpr
    intro ha
    have hp := ha.1.1
    change 0 < keys.length at hp
    scalar_tac
  next h =>
    have hp : 0 < keys.length := by scalar_tac
    dsimp only
    split
    next h =>
      apply (WP.spec_ok _).mpr
      intro ha
      have hmax := ha.1.2
      change keys.length ≤ 1048576 at hmax
      rw [← limit_val] at hmax
      scalar_tac
    next h =>
      have hmax : keys.length ≤ 1048576 := by rw [← limit_val]; scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec keys 0#usize (by scalar_tac))
      intro value hv
      change value = keys.val[0] at hv
      have h0 : keys.val[0]? = some value := by rw [List.getElem?_eq_getElem hp,← hv]
      apply WP.spec_bind (scan keys value h0 hp hmax)
      intro r hr
      obtain ⟨best,tied⟩ := r
      dsimp only at hr
      change (if tied = true then ok none else ok (some best)) ⦃ out => selectionPost keys.val out ⦄
      split
      next h =>
        apply (WP.spec_ok _).mpr
        intro ha
        exact hr.2 h ha.2
      next h =>
        have hf : tied = false := by cases tied <;> simp_all
        apply (WP.spec_ok _).mpr
        exact ⟨⟨hp,hmax⟩,hr.1 hf⟩

end AxiomAD.L4Campaign.StructuredSelection

namespace AxiomAD.L4Campaign.StructuredSelection
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev VecT := alloc.vec.Vec
-- false is multiplication, true is addition in the independent reference.
abbrev RefOp := Bool × Nat × Nat

def decodeDot : DotOp → RefOp
  | .Mul a b => (false,a.val,b.val)
  | .Add a b => (true,a.val,b.val)

def dotLen (n : Nat) : Nat := 2*n-1

noncomputable def dotPrefix (xs : List Operand) (base : Nat) : Nat → List RefOp
  | 0 => []
  | i+1 => dotPrefix xs base i ++
      [(false,(xs[i]?.getD ({left := 0#usize, right := 0#usize} : Operand)).left.val,(xs[i]?.getD ({left := 0#usize, right := 0#usize} : Operand)).right.val)] ++
      (if i=0 then [] else [(true,base+dotLen i-1,base+dotLen i)])

private theorem dot_length (xs : List Operand) (base i : Nat) :
    (dotPrefix xs base i).length = dotLen i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [dotPrefix,List.length_append,List.length_append,ih]
    by_cases h : i=0
    · simp [h,dotLen]
    · simp [h,dotLen]; omega

def operandsOK (xs : List Operand) (base n : Nat) : Prop :=
  ∀ j p, j < n → xs[j]? = some p → p.left.val < base ∧ p.right.val < base

private theorem operands_step (xs : List Operand) (base i : Nat) (p : Operand)
    (hp : xs[i]? = some p) :
    operandsOK xs base (i+1) ↔ operandsOK xs base i ∧ p.left.val < base ∧ p.right.val < base := by
  constructor
  · intro h
    exact ⟨fun j q hj hq => h j q (by omega) hq,h i p (by omega) hp⟩
  · intro ⟨h,ha,hb⟩ j q hj hq
    by_cases he : j=i
    · subst j
      rw [hp] at hq
      have eq := Option.some.inj hq
      subst q
      exact ⟨ha,hb⟩
    · exact h j q (by omega) hq

def dotAdmitted (xs : List Operand) (base : Nat) : Prop :=
  0 < xs.length ∧ xs.length ≤ 1048576 ∧ base ≤ 1048576 ∧
  base+dotLen xs.length ≤ 1048576 ∧ operandsOK xs base xs.length

def dotPost (xs : List Operand) (base : Nat) (out : Option (VecT DotOp × Usize)) : Prop :=
  match out with
  | none => ¬ dotAdmitted xs base
  | some (code,index) => dotAdmitted xs base ∧
      code.val.map decodeDot = dotPrefix xs base xs.length ∧ index.val+1 = base+dotLen xs.length

private theorem dot_loop_spec (xs : Slice Operand) (base n : Usize)
    (hn : n.val = xs.length) (hpos : 0 < n.val) (hcap : base.val+dotLen n.val ≤ 1048576) :
    dot_block_loop xs base n (alloc.vec.Vec.new DotOp) base true 0#usize ⦃ r =>
      r.1.val.map decodeDot = dotPrefix xs.val base.val n.val ∧
      r.2.1.val = base.val+dotLen n.val ∧ (r.2.2 = true ↔ operandsOK xs.val base.val n.val) ⦄ := by
  unfold dot_block_loop
  apply loop.spec_decr_nat (fun p : VecT DotOp × Usize × Bool × Usize => n.val-p.2.2.2.val)
    (fun p => p.2.2.2.val ≤ n.val ∧ p.1.val.map decodeDot = dotPrefix xs.val base.val p.2.2.2.val ∧
      p.2.1.val = base.val+dotLen p.2.2.2.val ∧
      (p.2.2.1 = true ↔ operandsOK xs.val base.val p.2.2.2.val)) _ _ _ ?_ ?_
  · rintro ⟨code,target,valid,i⟩ ⟨hi,hcode,htarget,hvalid⟩
    dsimp only at hi hcode htarget hvalid ⊢
    unfold dot_block_loop.body
    split
    next h =>
      have hb : i.val < n.val := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec xs i (by omega))
      intro p hp
      have hget : xs.val[i.val]? = some p := by
        rw [List.getElem?_eq_getElem (by omega : i.val < xs.length),← hp]
      have hstep := operands_step xs.val base.val i.val p hget
      have hv : (if valid = true then (if p.left < base then ok (decide (p.right < base)) else ok false) else ok false) =
          ok (decide (valid = true ∧ p.left.val < base.val ∧ p.right.val < base.val)) := by
        change (if valid = true then (if p.left.val < base.val then ok (decide (p.right.val < base.val)) else ok false) else ok false) = _
        cases valid <;> by_cases ha : p.left.val < base.val <;> by_cases hb' : p.right.val < base.val <;> simp [ha,hb']
      -- Reduce the nested pair projections before applying the pure Boolean contract.
      rw [hv,bind_ok]
      have hv' : (decide (valid = true ∧ p.left.val < base.val ∧ p.right.val < base.val) = true) ↔
          operandsOK xs.val base.val (i.val+1) := by
        rw [decide_eq_true_eq,hstep,← hvalid]
      have hlen : code.val.length = dotLen i.val := by
        have hl := congrArg List.length hcode
        simpa [dot_length] using hl
      have hroom : base.val+dotLen (i.val+1) ≤ 1048576 := by
        unfold dotLen at *
        omega
      apply WP.spec_bind (alloc.vec.Vec.push_spec code (.Mul p.left p.right) (by unfold dotLen at *; scalar_tac))
      intro code1 h1
      split
      next hne =>
        simp only [Aeneas.Std.bind_assoc,bind_ok]
        have hip : 0 < i.val := by scalar_tac
        have htpos : 0 < target.val := by unfold dotLen at htarget; omega
        apply WP.spec_bind (Usize.sub_spec (x := target) (y := 1#usize) (by scalar_tac))
        intro prev hprev
        have hprev' : prev.val = base.val+dotLen i.val-1 := by scalar_tac
        apply WP.spec_bind (alloc.vec.Vec.push_spec code1 (.Add prev target) (by rw [h1,List.length_append,List.length_singleton]; unfold dotLen at *; scalar_tac))
        intro code2 h2
        apply WP.spec_bind (Usize.add_spec (x := target) (y := 1#usize) (by unfold dotLen at *; scalar_tac))
        intro next hnext
        apply WP.spec_bind (Usize.add_spec (x := next) (y := 1#usize) (by unfold dotLen at *; scalar_tac))
        intro target' htarget'
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by unfold dotLen at *; scalar_tac))
        intro i' hi'
        have he : i'.val = i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_,?_,?_⟩,by omega⟩
        · rw [he,h2,h1,List.map_append,List.map_append,hcode,dotPrefix]
          simp [hget,decodeDot,Nat.ne_of_gt hip,hprev',htarget]
        · rw [he]
          unfold dotLen at *
          scalar_tac
        · rw [he]
          exact hv'
      next heq =>
        have hiz : i.val = 0 := by scalar_tac
        simp only [bind_ok]
        apply WP.spec_bind (Usize.add_spec (x := target) (y := 1#usize) (by unfold dotLen at *; scalar_tac))
        intro target' htarget'
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by unfold dotLen at *; scalar_tac))
        intro i' hi'
        have he : i'.val = i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_,?_,?_⟩,by omega⟩
        · rw [he,h1,List.map_append,hcode,dotPrefix]
          rw [hiz] at hget
          simp [hget,decodeDot,hiz]
        · rw [he]
          unfold dotLen at *
          scalar_tac
        · rw [he]
          exact hv'
    next h =>
      have he : i.val = n.val := by scalar_tac
      apply (WP.spec_ok _).mpr
      rw [← he]
      exact ⟨hcode,htarget,hvalid⟩
  · refine ⟨by scalar_tac,rfl,by simp [dotLen],?_⟩
    simp [operandsOK]

theorem dot_block_spec (xs : Slice Operand) (base : Usize) :
    dot_block xs base ⦃ out => dotPost xs.val base.val out ⦄ := by
  unfold dot_block
  dsimp only
  let n := xs.len
  have hn : n.val = xs.length := by scalar_tac
  have hn' : n.val = xs.val.length := hn
  have hlimit := limit_val
  change (if n = 0#usize then _ else _) ⦃ out => dotPost xs.val base.val out ⦄
  split
  next h =>
    apply (WP.spec_ok _).mpr
    intro ha
    have hp := ha.1
    change 0 < xs.length at hp
    scalar_tac
  next h =>
    have hp : 0 < n.val := by scalar_tac
    split
    next h =>
      apply (WP.spec_ok _).mpr
      intro ha
      have hmax := ha.2.1
      change xs.length ≤ 1048576 at hmax
      rw [← limit_val] at hmax
      scalar_tac
    next h =>
      have hmax : n.val ≤ 1048576 := by rw [← limit_val]; scalar_tac
      split
      next h =>
        apply (WP.spec_ok _).mpr
        intro ha
        have hbase := ha.2.2.1
        rw [← limit_val] at hbase
        scalar_tac
      next h =>
        have hbase : base.val ≤ 1048576 := by rw [← limit_val]; scalar_tac
        apply WP.spec_bind (Usize.mul_spec (x := 2#usize) (y := n) (by scalar_tac))
        intro twice ht
        apply WP.spec_bind (Usize.sub_spec (x := twice) (y := 1#usize) (by scalar_tac))
        intro len hl
        have hlen : len.val = dotLen n.val := by unfold dotLen; scalar_tac
        apply WP.spec_bind (Usize.sub_spec (x := LIMIT) (y := base) (by scalar_tac))
        intro room hr
        split
        next h =>
          apply (WP.spec_ok _).mpr
          intro ha
          have hc := ha.2.2.2.1
          change base.val+dotLen xs.length ≤ 1048576 at hc
          rw [← hn] at hc
          scalar_tac
        next h =>
          have hcap : base.val+dotLen n.val ≤ 1048576 := by scalar_tac
          apply WP.spec_bind (dot_loop_spec xs base n hn hp hcap)
          intro r hresult
          obtain ⟨code,target,valid⟩ := r
          dsimp only at hresult
          change (if valid = true then (do let index ← target - 1#usize; ok (some (code,index))) else ok none) ⦃ out => dotPost xs.val base.val out ⦄
          obtain ⟨hc,htarget,hvalid⟩ := hresult
          split
          next hv =>
            have hpos : 0 < target.val := by unfold dotLen at htarget; omega
            apply WP.spec_bind (Usize.sub_spec (x := target) (y := 1#usize) (by scalar_tac))
            intro index hi
            apply (WP.spec_ok _).mpr
            refine ⟨⟨by omega,by omega,hbase,?_,?_⟩,?_,?_⟩
            · change base.val+dotLen xs.length ≤ 1048576
              rwa [← hn]
            · rw [← hn']
              exact hvalid.mp hv
            · rw [← hn']; exact hc
            · rw [← hn']; scalar_tac
          next hv =>
            apply (WP.spec_ok _).mpr
            intro ha
            apply hv
            apply hvalid.mpr
            rw [hn]
            exact ha.2.2.2.2

end AxiomAD.L4Campaign.StructuredSelection

namespace AxiomAD.L4Campaign.StructuredSelection
set_option autoImplicit false

noncomputable def dotChronological (base : Nat) : List RefOp → Prop
  | [] => True
  | op::ops => op.2.1 < base ∧ op.2.2 < base ∧ dotChronological (base+1) ops

private theorem chronology_append (base : Nat) (xs ys : List RefOp) :
    dotChronological base (xs++ys) ↔ dotChronological base xs ∧ dotChronological (base+xs.length) ys := by
  induction xs generalizing base with
  | nil => simp [dotChronological]
  | cons x xs ih =>
    simp only [List.cons_append,dotChronological,ih,List.length_cons]
    rw [show base+1+xs.length = base+(xs.length+1) by omega]
    tauto

private theorem dot_chronological (xs : List Operand) (base i : Nat)
    (hi : i ≤ xs.length) (ho : operandsOK xs base i) : dotChronological base (dotPrefix xs base i) := by
  induction i with
  | zero => trivial
  | succ i ih =>
    have hb : i < xs.length := by omega
    have hget : xs[i]? = some xs[i] := List.getElem?_eq_getElem hb
    have hoper := (operands_step xs base i xs[i] hget).mp ho
    rw [dotPrefix,List.append_assoc,chronology_append,dot_length]
    refine ⟨ih (by omega) hoper.1,?_⟩
    by_cases hz : i = 0
    · subst i
      simp [hget,dotChronological,dotLen]
      exact hoper.2
    · have hp : 0 < dotLen i := by unfold dotLen; omega
      simp [hz,hget,dotChronological]
      obtain ⟨_,ha,hb'⟩ := hoper
      omega

theorem dot_block_schedule_spec (xs : Slice Operand) (base : Usize) :
    dot_block xs base ⦃ out => dotPost xs.val base.val out ∧
      match out with
      | none => True
      | some (code,index) => code.length = dotLen xs.length ∧
          dotChronological base.val (code.val.map decodeDot) ∧
          index.val+1 = base.val+code.length ∧ index.val < 1048576 ⦄ := by
  apply WP.spec_mono (dot_block_spec xs base)
  intro out ho
  refine ⟨ho,?_⟩
  cases out with
  | none => trivial
  | some result =>
    obtain ⟨code,index⟩ := result
    obtain ⟨hadm,hcode,hout⟩ := ho
    have hlen : code.val.length = dotLen xs.val.length := by
      have h := congrArg List.length hcode
      simpa [dot_length] using h
    have hbound := hadm.2.2.2.1
    refine ⟨hlen,?_,?_,by omega⟩
    · rw [hcode]
      exact dot_chronological xs.val base.val xs.val.length (Nat.le_refl _) hadm.2.2.2.2
    · change index.val+1 = base.val+code.val.length
      rw [hlen]
      exact hout

end AxiomAD.L4Campaign.StructuredSelection
