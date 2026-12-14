import StructuredMatrixGrid
import FiniteKeyReference
open Aeneas Aeneas.Std Result ControlFlow structured_matrix_grid

namespace AxiomAD.L4Campaign.MatrixGrid
open AxiomAD.L4Campaign.FiniteKeyReference
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem limit_val : LIMIT.val = 1048576 := by simp [LIMIT]
private theorem sign_val : SIGN.val = 9223372036854775808 := by simp [SIGN]
private theorem top_val : TOP.val = 18446744073709551615 := by simp [TOP]

private theorem normalize_spec (w : U64) :
    (if w = SIGN then ok 0#u64 else ok w) ⦃ r => r.val = canonicalNat w.val ⦄ := by
  unfold canonicalNat
  split
  next h =>
    subst w
    simp only [sign_val,ite_true]
    exact (WP.spec_ok _).mpr (by scalar_tac)
  next h =>
    have hn : w.val ≠ 9223372036854775808 := by rw [←sign_val]; scalar_tac
    simp only [hn,ite_false]
    exact (WP.spec_ok _).mpr rfl

private theorem raw_key_spec (w : U64) :
    (if w < SIGN then w + SIGN else TOP - w) ⦃ r =>
      r.val = if w.val < 9223372036854775808 then w.val+9223372036854775808 else 18446744073709551615-w.val ⦄ := by
  split
  next h =>
    have hlt : w.val < 9223372036854775808 := by rw [←sign_val]; scalar_tac
    have hs := sign_val
    simp only [hlt,ite_true]
    apply WP.spec_mono (U64.add_spec (x := w) (y := SIGN) (by scalar_tac))
    intro r hr
    simpa [sign_val] using hr
  next h =>
    have hlt : ¬ w.val < 9223372036854775808 := by rw [←sign_val]; scalar_tac
    have ht := top_val
    simp only [hlt,ite_false]
    apply WP.spec_mono (U64.sub_spec (x := TOP) (y := w) (by scalar_tac))
    intro r hr
    simpa [top_val] using hr.1

theorem finite_key_spec (word : U64) (maximum : Bool) :
    finite_key word maximum ⦃ out => out.map (fun k => k.val) = finiteKeyRef word.val maximum ⦄ := by
  unfold finite_key finiteKeyRef
  apply WP.spec_bind (U64.div_spec word (y := 4503599627370496#u64) (by scalar_tac))
  intro exponent he
  apply WP.spec_bind (U64.rem_spec exponent (y := 2048#u64) (by scalar_tac))
  intro bits hb
  have hex : bits.val = word.val / 4503599627370496 % 2048 := by scalar_tac
  split
  next h =>
    have hz : word.val / 4503599627370496 % 2048 = 2047 := by scalar_tac
    simp only [hz,ite_true]
    exact (WP.spec_ok _).mpr rfl
  next h =>
    have hz : word.val / 4503599627370496 % 2048 ≠ 2047 := by scalar_tac
    simp only [hz,ite_false]
    apply WP.spec_bind (normalize_spec word)
    intro normalized hn
    apply WP.spec_bind (raw_key_spec normalized)
    intro key hk
    have hk' : key.val = keyNat word.val := by rw [hk,hn]; rfl
    cases maximum
    · simp only [Bool.false_eq_true,ite_false]
      apply (WP.spec_ok _).mpr
      simp [hk']
    · simp only [ite_true]
      have ht := top_val
      apply WP.spec_bind (U64.sub_spec (x := TOP) (y := key) (by scalar_tac))
      intro r hr
      apply (WP.spec_ok _).mpr
      simp only [Option.map_some,Option.some.injEq]
      rw [hr.1,ht,hk']

abbrev RefOperand := Nat × Nat

def operandAt (inner cols left q : Nat) : RefOperand :=
  (q/(cols*inner)*inner+q%inner,left+(q%inner)*cols+(q/inner)%cols)

def gridPrefix (inner cols left count : Nat) : List RefOperand :=
  (List.range count).map (operandAt inner cols left)

def decodeOperand (p : GridOperand) : RefOperand := (p.left.val,p.right.val)

private theorem prefix_length (inner cols left count : Nat) :
    (gridPrefix inner cols left count).length = count := by simp [gridPrefix]

private theorem prefix_step (inner cols left q : Nat) :
    gridPrefix inner cols left (q+1) = gridPrefix inner cols left q ++ [operandAt inner cols left q] := by
  simp [gridPrefix,List.range_succ]

private theorem loop_spec (inner cols left count stride : U64)
    (hi : 0 < inner.val) (hc : 0 < cols.val) (hs : stride.val = cols.val*inner.val)
    (hiM : inner.val ≤ 1048576) (hcM : cols.val ≤ 1048576)
    (hlM : left.val ≤ 1048576) (hnM : count.val ≤ 1048576) :
    matrix_grid_loop inner cols left count stride (alloc.vec.Vec.new GridOperand) 0#u64 ⦃ out =>
      out.val.map decodeOperand = gridPrefix inner.val cols.val left.val count.val ⦄ := by
  unfold matrix_grid_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec GridOperand × U64 => count.val-p.2.val)
    (fun p => p.2.val ≤ count.val ∧ p.1.val.map decodeOperand = gridPrefix inner.val cols.val left.val p.2.val) _ _ _ ?_ ?_
  · rintro ⟨ops,q⟩ ⟨hq,hops⟩
    dsimp only at hq hops ⊢
    unfold matrix_grid_loop.body
    split
    next h =>
      have hq' : q.val < count.val := by scalar_tac
      have hstride : 0 < stride.val := by rw [hs]; exact Nat.mul_pos hc hi
      apply WP.spec_bind (U64.div_spec q (y := stride) (by omega))
      intro row hr
      have hrM : row.val ≤ 1048576 := by rw [hr]; exact (Nat.div_le_self _ _).trans (by omega)
      apply WP.spec_bind (U64.div_spec q (y := inner) (by omega))
      intro index hindex
      apply WP.spec_bind (U64.rem_spec index (y := cols) (by omega))
      intro col hcol
      have hcol' : col.val < cols.val := by rw [hcol]; exact Nat.mod_lt _ hc
      apply WP.spec_bind (U64.rem_spec q (y := inner) (by omega))
      intro k hk
      have hk' : k.val < inner.val := by rw [hk]; exact Nat.mod_lt _ hi
      have hmul1 : row.val*inner.val ≤ 1048576*1048576 := Nat.mul_le_mul hrM hiM
      apply WP.spec_bind (U64.mul_spec (x := row) (y := inner) (by scalar_tac))
      intro a ha
      apply WP.spec_bind (U64.add_spec (x := a) (y := k) (by scalar_tac))
      intro ai hai
      have hmul2 : k.val*cols.val ≤ 1048576*1048576 := Nat.mul_le_mul (by omega) hcM
      apply WP.spec_bind (U64.mul_spec (x := k) (y := cols) (by scalar_tac))
      intro b hb
      apply WP.spec_bind (U64.add_spec (x := left) (y := b) (by scalar_tac))
      intro bi hbi
      apply WP.spec_bind (U64.add_spec (x := bi) (y := col) (by scalar_tac))
      intro bj hbj
      have hlen : ops.val.length = q.val := by
        have hl := congrArg List.length hops
        simpa [prefix_length] using hl
      apply WP.spec_bind (alloc.vec.Vec.push_spec ops ({left := ai,right := bj} : GridOperand) (by scalar_tac))
      intro ops' hops'
      apply WP.spec_bind (U64.add_spec (x := q) (y := 1#u64) (by scalar_tac))
      intro q' hq''
      have hnext : q'.val = q.val+1 := by scalar_tac
      apply (WP.spec_ok _).mpr
      dsimp only
      refine ⟨⟨by omega,?_⟩,by omega⟩
      rw [hnext,hops',List.map_append,hops,prefix_step]
      simp only [List.map_singleton,decodeOperand,operandAt,Prod.mk.injEq,List.append_cancel_left_eq,List.cons.injEq,and_true]
      rw [hai,ha,hr,hs,hk,hbj,hbi,hb,hk,hcol,hindex]
      exact ⟨rfl,rfl⟩
    next h =>
      have he : q.val = count.val := by scalar_tac
      exact (WP.spec_ok _).mpr (by rw [←he]; exact hops)
  · refine ⟨by scalar_tac,?_⟩
    rfl

def shapeTotal (rows inner cols : Nat) : Nat := rows*inner+inner*cols+rows*cols*(2*inner-1)

def shapeAdmitted (rows inner cols : Nat) : Prop :=
  0 < rows ∧ 0 < inner ∧ 0 < cols ∧ rows ≤ 1048576 ∧ inner ≤ 1048576 ∧ cols ≤ 1048576 ∧
  shapeTotal rows inner cols ≤ 1048576

def gridPost (rows inner cols : Nat) (out : Option MatrixGrid) : Prop :=
  match out with
  | none => ¬ shapeAdmitted rows inner cols
  | some g => shapeAdmitted rows inner cols ∧
      g.inputs.val = rows*inner+inner*cols ∧ g.per.val = 2*inner-1 ∧
      g.total.val = shapeTotal rows inner cols ∧
      g.operands.val.map decodeOperand = gridPrefix inner cols (rows*inner) (rows*cols*inner)

theorem matrix_grid_spec (rows inner cols : U64) :
    matrix_grid rows inner cols ⦃ out => gridPost rows.val inner.val cols.val out ⦄ := by
  unfold matrix_grid
  have hlimit := limit_val
  split
  next h =>
    apply (WP.spec_ok _).mpr
    intro ha
    have hr := ha.1
    scalar_tac
  next h =>
    have hr : 0 < rows.val := by scalar_tac
    split
    next h =>
      apply (WP.spec_ok _).mpr
      intro ha
      have hi := ha.2.1
      scalar_tac
    next h =>
      have hi : 0 < inner.val := by scalar_tac
      split
      next h =>
        apply (WP.spec_ok _).mpr
        intro ha
        have hc := ha.2.2.1
        scalar_tac
      next h =>
        have hc : 0 < cols.val := by scalar_tac
        split
        next h =>
          apply (WP.spec_ok _).mpr
          intro ha
          have hM := ha.2.2.2.1
          scalar_tac
        next h =>
          have hrM : rows.val ≤ 1048576 := by scalar_tac
          split
          next h =>
            apply (WP.spec_ok _).mpr
            intro ha
            have hM := ha.2.2.2.2.1
            scalar_tac
          next h =>
            have hiM : inner.val ≤ 1048576 := by scalar_tac
            split
            next h =>
              apply (WP.spec_ok _).mpr
              intro ha
              have hM := ha.2.2.2.2.2.1
              scalar_tac
            next h =>
              have hcM : cols.val ≤ 1048576 := by scalar_tac
              have hleftM : rows.val*inner.val ≤ 1048576*1048576 := Nat.mul_le_mul hrM hiM
              have hrightM : inner.val*cols.val ≤ 1048576*1048576 := Nat.mul_le_mul hiM hcM
              apply WP.spec_bind (U64.mul_spec (x := rows) (y := inner) (by scalar_tac))
              intro left hl
              apply WP.spec_bind (U64.mul_spec (x := inner) (y := cols) (by scalar_tac))
              intro right hh
              apply WP.spec_bind (U64.add_spec (x := left) (y := right) (by scalar_tac))
              intro inputs hin
              apply WP.spec_bind (U64.mul_spec (x := 2#u64) (y := inner) (by scalar_tac))
              intro twice htwice
              apply WP.spec_bind (U64.sub_spec (x := twice) (y := 1#u64) (by scalar_tac))
              intro per hper
              have hp : per.val = 2*inner.val-1 := by scalar_tac
              have hperM : per.val ≤ 2097152 := by omega
              have hcellsM : rows.val*cols.val ≤ 1048576*1048576 := Nat.mul_le_mul hrM hcM
              apply WP.spec_bind (U64.mul_spec (x := rows) (y := cols) (by scalar_tac))
              intro cells hcells
              have hopsM : cells.val*per.val ≤ (1048576*1048576)*2097152 :=
                Nat.mul_le_mul (by omega) hperM
              apply WP.spec_bind (U64.mul_spec (x := cells) (y := per) (by scalar_tac))
              intro ops hops
              apply WP.spec_bind (U64.add_spec (x := inputs) (y := ops) (by scalar_tac))
              intro total ht
              have ht' : total.val = shapeTotal rows.val inner.val cols.val := by
                unfold shapeTotal
                rw [ht,hin,hl,hh,hops,hcells,hp]
              split
              next h =>
                apply (WP.spec_ok _).mpr
                intro ha
                have hM := ha.2.2.2.2.2.2
                scalar_tac
              next h =>
                have htM : total.val ≤ 1048576 := by scalar_tac
                have hci : cells.val*inner.val ≤ cells.val*per.val := Nat.mul_le_mul_left _ (by omega)
                have hcM' : cells.val*inner.val ≤ 1048576 := by omega
                have hlM : left.val ≤ 1048576 := by omega
                apply WP.spec_bind (U64.mul_spec (x := cells) (y := inner) (by scalar_tac))
                intro count hcount
                apply WP.spec_bind (U64.mul_spec (x := cols) (y := inner) (by
                  have hm := Nat.mul_le_mul hcM hiM
                  scalar_tac))
                intro stride hstride
                apply WP.spec_bind (loop_spec inner cols left count stride hi hc hstride hiM hcM hlM (by omega))
                intro operands hgrid
                apply (WP.spec_ok _).mpr
                refine ⟨⟨hr,hi,hc,hrM,hiM,hcM,by omega⟩,?_,hp,ht',?_⟩
                · change inputs.val = rows.val*inner.val+inner.val*cols.val
                  rw [hin,hl,hh]
                · change operands.val.map decodeOperand = _
                  rw [hgrid,hl,hcount,hcells]

-- Every operand refers to an original input, not a future output.  The
-- reference uses the independent row-major formula, not the native loop.
private theorem operand_bounds (rows inner cols q : Nat)
    (_hr : 0 < rows) (hi : 0 < inner) (hc : 0 < cols) (hq : q < rows*cols*inner) :
    (operandAt inner cols (rows*inner) q).1 < rows*inner ∧
    rows*inner ≤ (operandAt inner cols (rows*inner) q).2 ∧
    (operandAt inner cols (rows*inner) q).2 < rows*inner+inner*cols := by
  have hrow : q/(cols*inner) < rows := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hc hi)).2 (by
    rwa [Nat.mul_assoc] at hq)
  have hk : q%inner < inner := Nat.mod_lt _ hi
  have hcol : (q/inner)%cols < cols := Nat.mod_lt _ hc
  have hL : (q/(cols*inner)+1)*inner ≤ rows*inner := Nat.mul_le_mul_right _ (by omega)
  have hR : (q%inner+1)*cols ≤ inner*cols := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul,Nat.one_mul] at hL hR
  unfold operandAt
  dsimp only
  omega

theorem grid_success_bounds (rows inner cols : U64) :
    matrix_grid rows inner cols ⦃ out => gridPost rows.val inner.val cols.val out ∧
      match out with
      | none => True
      | some g => g.operands.val.length = rows.val*cols.val*inner.val ∧
          ∀ (q : Nat) (p : GridOperand), g.operands.val[q]? = some p →
            p.left.val < rows.val*inner.val ∧ rows.val*inner.val ≤ p.right.val ∧ p.right.val < g.inputs.val ⦄ := by
  apply WP.spec_mono (matrix_grid_spec rows inner cols)
  intro out hout
  refine ⟨hout,?_⟩
  cases out with
  | none => trivial
  | some g =>
    obtain ⟨ha,hin,_,_,hgrid⟩ := hout
    have hlen : g.operands.val.length = rows.val*cols.val*inner.val := by
      have hl := congrArg List.length hgrid
      simpa [prefix_length] using hl
    refine ⟨hlen,?_⟩
    intro q p hp
    have hq : q < g.operands.val.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hp
      contradiction
    have hget : g.operands.val[q] = p := by simpa [List.getElem?_eq_getElem hq] using hp
    have hq' : q < rows.val*cols.val*inner.val := by omega
    have hmap := congrArg (fun xs : List RefOperand => xs[q]?) hgrid
    have hqmap : q < (g.operands.val.map decodeOperand).length := by simp [hq]
    have hqref : q < (gridPrefix inner.val cols.val (rows.val*inner.val) (rows.val*cols.val*inner.val)).length := by simp [prefix_length,hq']
    rw [List.getElem?_eq_getElem hqmap,List.getElem?_eq_getElem hqref,List.getElem_map,hget] at hmap
    have he := Option.some.inj hmap
    simp only [gridPrefix,List.getElem_map,List.getElem_range] at he
    rw [hin]
    have hb := operand_bounds rows.val inner.val cols.val q ha.1 ha.2.1 ha.2.2.1 hq'
    rw [←he] at hb
    exact hb

def pairKeyRef (x : KeyInput) (maximum : Bool) : Option Nat :=
  if x.direction.val / 4503599627370496 % 2048 = 2047 then none
  else finiteKeyRef x.value.val maximum

theorem finite_pair_key_spec (x : KeyInput) (maximum : Bool) :
    finite_pair_key x maximum ⦃ r => r.map (fun k => k.val) = pairKeyRef x maximum ⦄ := by
  unfold finite_pair_key pairKeyRef
  apply WP.spec_bind (U64.div_spec x.direction (y := 4503599627370496#u64) (by scalar_tac))
  intro exponent he
  apply WP.spec_bind (U64.rem_spec exponent (y := 2048#u64) (by scalar_tac))
  intro bits hb
  have hex : bits.val = x.direction.val / 4503599627370496 % 2048 := by scalar_tac
  split
  next h =>
    have hz : x.direction.val / 4503599627370496 % 2048 = 2047 := by scalar_tac
    simp only [hz,ite_true]
    exact (WP.spec_ok _).mpr rfl
  next h =>
    have hz : x.direction.val / 4503599627370496 % 2048 ≠ 2047 := by scalar_tac
    simp only [hz,ite_false]
    exact finite_key_spec x.value maximum

def keyAt (xs : List KeyInput) (maximum : Bool) (i : Nat) : Option Nat :=
  xs[i]?.bind (fun x => pairKeyRef x maximum)

def keyPrefix (xs : List KeyInput) (maximum : Bool) (n : Nat) : List Nat :=
  (List.range n).map (fun i => (keyAt xs maximum i).getD 0)

def keyValid (xs : List KeyInput) (maximum : Bool) (n : Nat) : Prop :=
  ∀ i < n, (keyAt xs maximum i).isSome = true

private theorem key_step (xs : List KeyInput) (maximum : Bool) (i : Nat) :
    keyPrefix xs maximum (i+1) = keyPrefix xs maximum i ++ [(keyAt xs maximum i).getD 0] := by
  simp [keyPrefix,List.range_succ]

private theorem valid_step (xs : List KeyInput) (maximum : Bool) (i : Nat) :
    keyValid xs maximum (i+1) ↔ keyValid xs maximum i ∧ (keyAt xs maximum i).isSome = true := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega),h i (by omega)⟩
  · intro ⟨h,hk⟩ j hj
    by_cases he : j=i
    · simpa [he] using hk
    · exact h j (by omega)

private theorem keys_loop_spec (xs : Slice KeyInput) (maximum : Bool) (n : Usize)
    (hn : n.val = xs.length) (hmax : n.val ≤ 1048576) :
    finite_keys_loop xs maximum n (alloc.vec.Vec.new U64) true 0#usize ⦃ out =>
      out.1.val.map (fun k => k.val) = keyPrefix xs.val maximum n.val ∧
      (out.2 = true ↔ keyValid xs.val maximum n.val) ⦄ := by
  unfold finite_keys_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U64 × Bool × Usize => n.val-p.2.2.val)
    (fun p => p.2.2.val ≤ n.val ∧ p.1.val.map (fun k => k.val) = keyPrefix xs.val maximum p.2.2.val ∧
      (p.2.1 = true ↔ keyValid xs.val maximum p.2.2.val)) _ _ _ ?_ ?_
  · rintro ⟨keys,valid,i⟩ ⟨hi,hkeys,hvalid⟩
    dsimp only at hi hkeys hvalid ⊢
    unfold finite_keys_loop.body
    split
    next h =>
      have hb : i.val < n.val := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec xs i (by omega))
      intro x hx
      have hx' : xs.val[i.val]? = some x := by rw [List.getElem?_eq_getElem (by omega : i.val < xs.length),←hx]
      apply WP.spec_bind (finite_pair_key_spec x maximum)
      intro o ho
      have hkey : keyAt xs.val maximum i.val = o.map (fun k => k.val) := by
        simp [keyAt,hx',ho]
      have hlen : keys.val.length = i.val := by
        have hl := congrArg List.length hkeys
        simpa [keyPrefix] using hl
      cases o with
      | none =>
        simp only [Aeneas.Std.bind_assoc,bind_ok]
        apply WP.spec_bind (alloc.vec.Vec.push_spec keys 0#u64 (by scalar_tac))
        intro keys' hkeys'
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        intro i' hi'
        have he : i'.val = i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_,?_⟩,by omega⟩
        · rw [he,hkeys',List.map_append,hkeys,key_step,hkey]
          simp
        · rw [he,valid_step,hkey]
          simp
      | some k =>
        simp only [Aeneas.Std.bind_assoc,bind_ok]
        apply WP.spec_bind (alloc.vec.Vec.push_spec keys k (by scalar_tac))
        intro keys' hkeys'
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        intro i' hi'
        have he : i'.val = i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_,?_⟩,by omega⟩
        · rw [he,hkeys',List.map_append,hkeys,key_step,hkey]
          rfl
        · rw [he,valid_step,hkey]
          simpa using hvalid
    next h =>
      have he : i.val = n.val := by scalar_tac
      exact (WP.spec_ok _).mpr (by rw [←he]; exact ⟨hkeys,hvalid⟩)
  · refine ⟨by scalar_tac,rfl,?_⟩
    simp [keyValid]

def keysAdmitted (xs : List KeyInput) (maximum : Bool) : Prop :=
  0 < xs.length ∧ xs.length ≤ 1048576 ∧ keyValid xs maximum xs.length

def keysPost (xs : List KeyInput) (maximum : Bool) (out : Option (alloc.vec.Vec U64)) : Prop :=
  match out with
  | none => ¬ keysAdmitted xs maximum
  | some keys => keysAdmitted xs maximum ∧ keys.val.map (fun k => k.val) = keyPrefix xs maximum xs.length

theorem finite_keys_spec (xs : Slice KeyInput) (maximum : Bool) :
    finite_keys xs maximum ⦃ out => keysPost xs.val maximum out ⦄ := by
  unfold finite_keys
  dsimp only
  let n := xs.len
  have hn : n.val = xs.length := by scalar_tac
  have hn' : n.val = xs.val.length := hn
  change (if n = 0#usize then _ else _) ⦃ out => keysPost xs.val maximum out ⦄
  split
  next h =>
    apply (WP.spec_ok _).mpr
    intro ha
    have hp := ha.1
    change 0 < xs.length at hp
    scalar_tac
  next h =>
    have hpos : 0 < n.val := by scalar_tac
    have hlim' : KEY_LIMIT.val = 1048576 := by simp [KEY_LIMIT]
    split
    next h =>
      apply (WP.spec_ok _).mpr
      intro ha
      have hmax := ha.2.1
      change xs.length ≤ 1048576 at hmax
      scalar_tac
    next h =>
      have hmax : n.val ≤ 1048576 := by scalar_tac
      apply WP.spec_bind (keys_loop_spec xs maximum n hn hmax)
      intro result hr
      obtain ⟨keys,valid⟩ := result
      dsimp only at hr
      change (if valid = true then ok (some keys) else ok none) ⦃ out => keysPost xs.val maximum out ⦄
      split
      next h =>
        apply (WP.spec_ok _).mpr
        refine ⟨⟨by omega,by omega,?_⟩,?_⟩
        · rw [←hn']; exact hr.2.mp h
        · rw [←hn']; exact hr.1
      next h =>
        apply (WP.spec_ok _).mpr
        intro ha
        apply h
        apply hr.2.mpr
        rw [hn']
        exact ha.2.2

end AxiomAD.L4Campaign.MatrixGrid
