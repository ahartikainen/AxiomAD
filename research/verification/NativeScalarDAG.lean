import NativeScalarGraphCompiler

/-! Deterministic append-only DAG lowering. Sharing is structural equality of
ordered opcode/operand rows, not a floating-point algebraic rewrite. The
prefix registers are never interned with operation results. Mapped inputs
allow a later tape compiler to lower bounded local expressions directly. -/
namespace AxiomADResearch.NativeScalarDAG
open NativeScalarGraphCompiler NativeScalarGraphSymbolic NativeScalarGraphReal
open NativeTraceBudget NativeTraceBinding NativeArithmeticTrace NativeSignedError
open Aeneas Aeneas.Std Result native_guards

abbrev Code := List CodeRow

def intern (base : Nat) (rs : Code) (r : CodeRow) : Code × Nat :=
  match rs.findIdx? (fun x => decide (x = r)) with
  | some i => (rs,base+i)
  | none => (rs++[r],base+rs.length)

theorem rows_prefix (p : Nat → CodeRow → Prop) (s : Nat) (rs ts : Code)
    (h : rs <+: ts) (ht : allRows p s ts) : allRows p s rs := by
  obtain ⟨tail, rfl⟩ := h
  exact ((allRows_append p s rs tail).mp ht).1

theorem intern_prefix (base : Nat) (rs : Code) (r : CodeRow) : rs <+: (intern base rs r).1 := by
  unfold intern
  split
  · exact List.prefix_rfl
  · exact List.prefix_append _ _

theorem intern_layout (base : Nat) (rs : Code) (r : CodeRow)
    (hs : allRows rowLayout base rs) (hr : rowLayout (base+rs.length) r) :
    allRows rowLayout base (intern base rs r).1 ∧
      (intern base rs r).2 < base+(intern base rs r).1.length := by
  unfold intern
  split
  next i hi =>
    have ⟨h,_,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    exact ⟨hs,by simp; omega⟩
  next _ =>
    simp [allRows_append,allRows,hs,hr]

theorem intern_sound (base : Nat) (rs : Code) (r : CodeRow) (v : Nat → ℝ)
    (hm : allRows (rowMeaning v) base (intern base rs r).1) :
    v (intern base rs r).2 = realOp r.op (v r.a) (v r.b) (v r.c) := by
  unfold intern at hm ⊢
  cases hi : rs.findIdx? (fun x => decide (x = r)) with
  | some i =>
    simp only [hi] at hm ⊢
    obtain ⟨h,he,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    have he' : rs[i] = r := of_decide_eq_true he
    have hrow := (allRows_index (rowMeaning v) base rs).mp hm i h
    rw [he'] at hrow
    exact hrow
  | none =>
    simp only [hi] at hm ⊢
    exact ((allRows_append _ _ _ _).mp hm).2.1

/-- Lower a local expression using an externally allocated register map.
The three constant slots are the last three entries of the fixed prefix. -/
def lowerMapped (e : Expr n) (refs : Fin n → Nat) (base : Nat) (rs : Code) : Code × Nat :=
  match e with
  | .input i => (rs,refs i)
  | .constant c => (rs,base-3+c.val)
  | .apply op a b c =>
    let ra := lowerMapped a refs base rs
    let rb := lowerMapped b refs base ra.1
    let rc := lowerMapped c refs base rb.1
    intern base rc.1 ⟨op.val,ra.2,rb.2,rc.2⟩

theorem lowerMapped_prefix (e : Expr n) (refs : Fin n → Nat) (base : Nat) (rs : Code) :
    rs <+: (lowerMapped e refs base rs).1 := by
  induction e generalizing rs with
  | input _ => exact List.prefix_rfl
  | constant _ => exact List.prefix_rfl
  | apply op a b c ia ib ic =>
    simp only [lowerMapped]
    exact (ia _).trans ((ib _).trans ((ic _).trans (intern_prefix _ _ _)))

theorem lowerMapped_layout (e : Expr n) (refs : Fin n → Nat) (base : Nat) (rs : Code)
    (hb : 3 ≤ base) (href : ∀ i, refs i < base+rs.length) (hl : allRows rowLayout base rs) :
    allRows rowLayout base (lowerMapped e refs base rs).1 ∧
      (lowerMapped e refs base rs).2 < base+(lowerMapped e refs base rs).1.length := by
  induction e generalizing rs with
  | input i => exact ⟨hl,href i⟩
  | constant c => simp only [lowerMapped]; exact ⟨hl,by omega⟩
  | apply op a b c ia ib ic =>
    let ra := lowerMapped a refs base rs
    let rb := lowerMapped b refs base ra.1
    let rc := lowerMapped c refs base rb.1
    have ha := ia rs href hl
    have hpa : rs.length ≤ ra.1.length := (lowerMapped_prefix a refs base rs).length_le
    have hb' := ib ra.1 (fun i => by have := href i; omega) ha.1
    have hpb : ra.1.length ≤ rb.1.length := (lowerMapped_prefix b refs base ra.1).length_le
    have hc := ic rb.1 (fun i => by have := href i; omega) hb'.1
    have hpc : rb.1.length ≤ rc.1.length := (lowerMapped_prefix c refs base rb.1).length_le
    change allRows rowLayout base (intern base rc.1 ⟨op.val,ra.2,rb.2,rc.2⟩).1 ∧ _
    change allRows rowLayout base rc.1 ∧ rc.2 < base+rc.1.length at hc
    change allRows rowLayout base rb.1 ∧ rb.2 < base+rb.1.length at hb'
    change allRows rowLayout base ra.1 ∧ ra.2 < base+ra.1.length at ha
    apply intern_layout base rc.1 _ hc.1
    simp only [rowLayout]
    exact ⟨by omega,by omega,by omega,hc.2⟩

theorem lowerMapped_sound (e : Expr n) (refs : Fin n → Nat) (base : Nat) (rs : Code)
    (v : Nat → ℝ) (hz : ∀ c : Fin 3, v (base-3+c.val) = (c.val : ℝ))
    (hm : allRows (rowMeaning v) base (lowerMapped e refs base rs).1) :
    v (lowerMapped e refs base rs).2 = denote (fun i => v (refs i)) e := by
  induction e generalizing rs with
  | input _ => rfl
  | constant c => exact hz c
  | apply op a b c ia ib ic =>
    let ra := lowerMapped a refs base rs
    let rb := lowerMapped b refs base ra.1
    let rc := lowerMapped c refs base rb.1
    let row : CodeRow := ⟨op.val,ra.2,rb.2,rc.2⟩
    change allRows (rowMeaning v) base (intern base rc.1 row).1 at hm
    have hc := rows_prefix _ _ _ _ (intern_prefix base rc.1 row) hm
    have hb := rows_prefix _ _ _ _ (lowerMapped_prefix c refs base rb.1) hc
    have ha := rows_prefix _ _ _ _ (lowerMapped_prefix b refs base ra.1) hb
    change v (intern base rc.1 row).2 = _
    rw [intern_sound _ _ _ _ hm]
    change realOp op.val (v ra.2) (v rb.2) (v rc.2) = _
    rw [ia rs ha,ib ra.1 hb,ic rb.1 hc]
    rfl

def lowerMappedMany (es : List (Expr n)) (refs : Fin n → Nat) (base : Nat) (rs : Code) : Code × List Nat :=
  match es with
  | [] => (rs,[])
  | e::rest =>
    let r := lowerMapped e refs base rs
    let rt := lowerMappedMany rest refs base r.1
    (rt.1,r.2::rt.2)

theorem lowerMappedMany_prefix (es : List (Expr n)) (refs : Fin n → Nat) (base : Nat) (rs : Code) :
    rs <+: (lowerMappedMany es refs base rs).1 := by
  induction es generalizing rs with
  | nil => exact List.prefix_rfl
  | cons e es ih => exact (lowerMapped_prefix e refs base rs).trans (ih _)

theorem lowerMappedMany_layout (es : List (Expr n)) (refs : Fin n → Nat) (base : Nat) (rs : Code)
    (hb : 3 ≤ base) (href : ∀ i, refs i < base+rs.length) (hl : allRows rowLayout base rs) :
    allRows rowLayout base (lowerMappedMany es refs base rs).1 ∧
      ∀ i ∈ (lowerMappedMany es refs base rs).2, i < base+(lowerMappedMany es refs base rs).1.length := by
  induction es generalizing rs with
  | nil => simpa [lowerMappedMany] using hl
  | cons e es ih =>
    let r := lowerMapped e refs base rs
    let rt := lowerMappedMany es refs base r.1
    have he := lowerMapped_layout e refs base rs hb href hl
    have hp : rs.length ≤ r.1.length := (lowerMapped_prefix e refs base rs).length_le
    have ht := ih r.1 (fun i => by have := href i; omega) he.1
    have hpt : r.1.length ≤ rt.1.length := (lowerMappedMany_prefix es refs base r.1).length_le
    change allRows rowLayout base rt.1 ∧ ∀ i ∈ r.2::rt.2, i < base+rt.1.length
    refine ⟨ht.1,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · have he' : r.2 < base+r.1.length := he.2
      omega
    · exact ht.2 i hi

theorem lowerMappedMany_sound (es : List (Expr n)) (refs : Fin n → Nat) (base : Nat) (rs : Code)
    (v : Nat → ℝ) (hz : ∀ c : Fin 3, v (base-3+c.val) = (c.val : ℝ))
    (hm : allRows (rowMeaning v) base (lowerMappedMany es refs base rs).1) :
    (lowerMappedMany es refs base rs).2.map v = es.map (denote (fun i => v (refs i))) := by
  induction es generalizing rs with
  | nil => rfl
  | cons e es ih =>
    simp only [lowerMappedMany,List.map_cons]
    have he := rows_prefix _ _ _ _ (lowerMappedMany_prefix es refs base (lowerMapped e refs base rs).1) hm
    rw [lowerMapped_sound _ _ _ _ _ hz he,ih _ hm]

def compileShared (t : Tape k m) (output : Fin m) : Code × List Nat :=
  lowerMappedMany (outputs t output) Fin.val (k+k+3) []

theorem compileShared_layout (t : Tape k m) (output : Fin m) :
    allRows rowLayout (k+k+3) (compileShared t output).1 ∧
      ∀ i ∈ (compileShared t output).2, i < k+k+3+(compileShared t output).1.length := by
  exact lowerMappedMany_layout _ _ _ _ (by omega) (fun i => by simp; omega) trivial

theorem compileShared_sound (t : Tape k m) (output : Fin m) (x : Env (k+k)) (v : Nat → ℝ)
    (hp : prefixMeaning x v) (hr : allRows (rowMeaning v) (k+k+3) (compileShared t output).1) :
    (compileShared t output).2.map v =
      targets t output (interpret x (inputExpr k)) (interpret x (directionExpr k)) := by
  rw [compileShared,lowerMappedMany_sound _ _ _ _ _ (by simpa using hp.2) hr]
  rw [show (fun i : Fin (k+k) => v i.val) = x from funext hp.1,outputs_sound]

end AxiomADResearch.NativeScalarDAG
