import MatrixAssembly
open Aeneas Aeneas.Std Result ControlFlow matrix_assembly

namespace AxiomAD.L4Campaign.NativeMatrixAssembly
set_option autoImplicit false
set_option maxHeartbeats 3000000
abbrev VecT := alloc.vec.Vec

private theorem limit_val : LIMIT.val = 1048576 := by simp [LIMIT]

private theorem append_loop_spec {T : Type} (block : Slice T) (original : VecT T)
    (hmax : original.length + block.length ≤ 1048576) :
    append_block_loop block original 0#usize ⦃ r => r.val = original.val ++ block.val ⦄ := by
  unfold append_block_loop
  apply loop.spec_decr_nat (fun p : VecT T × Usize => block.length-p.2.val)
    (fun p => p.2.val ≤ block.length ∧ p.1.val = original.val ++ block.val.take p.2.val) _ _ _ ?_ ?_
  · rintro ⟨code,i⟩ ⟨hi,hcode⟩
    dsimp only at hi hcode ⊢
    have hl : code.length = original.length+i.val := by
      change code.val.length = original.val.length+i.val
      rw [hcode,List.length_append,List.length_take,Nat.min_eq_left hi]
    unfold append_block_loop.body
    dsimp only
    split
    next h =>
      have hb : i.val < block.length := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec block i (by scalar_tac))
      intro t ht
      apply WP.spec_bind (alloc.vec.Vec.push_spec code t (by scalar_tac))
      intro next hn
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      intro j hj
      have he : j.val = i.val+1 := by scalar_tac
      apply (WP.spec_ok _).mpr
      dsimp only
      refine ⟨⟨by omega,?_⟩,by omega⟩
      have hget : block.val[i.val]? = some t := by
        rw [List.getElem?_eq_getElem hb, ←ht]
      rw [hn,hcode,he]
      rw [List.take_add_one, hget]
      simp [List.append_assoc]
    next h =>
      have he : i.val = block.length := by scalar_tac
      apply (WP.spec_ok _).mpr
      simpa [he] using hcode
  · simp

-- All shape constraints are stated over unbounded natural numbers. Exact
-- rejection includes malformed existing prefixes, excessive block length,
-- exhausted output capacity and a mismatched final register.
def appendAdmitted {T : Type} (inputs per total cells : Nat) (plan : Assembly T)
    (block : Slice T) (output : Nat) : Prop :=
  inputs ≤ 1048576 ∧ 0 < per ∧ per ≤ 1048576 ∧ total ≤ 1048576 ∧ cells ≤ 1048576 ∧
  plan.code.length ≤ 1048576 ∧ plan.outputs.length < cells ∧ block.length = per ∧
  inputs+plan.code.length+per ≤ total ∧ output+1 = inputs+plan.code.length+per

def appendPost {T : Type} (inputs per total cells : Nat) (plan : Assembly T)
    (block : Slice T) (output : Usize) (r : Option (Assembly T)) : Prop :=
  match r with
  | none => ¬ appendAdmitted inputs per total cells plan block output.val
  | some p => appendAdmitted inputs per total cells plan block output.val ∧
      p.code.val = plan.code.val ++ block.val ∧ p.outputs.val = plan.outputs.val ++ [output]

theorem append_block_spec {T : Type} (copy : core.marker.Copy T)
    (inputs per total cells : Usize) (plan : Assembly T) (block : Slice T) (output : Usize) :
    append_block copy inputs per total cells plan block output ⦃ r =>
      appendPost inputs.val per.val total.val cells.val plan block output r ⦄ := by
  unfold append_block
  dsimp only
  have hlimit := limit_val
  split
  next h =>
    apply (WP.spec_ok _).mpr
    unfold appendPost appendAdmitted
    rintro ⟨h1,_⟩
    scalar_tac
  next h =>
    have hin : inputs.val ≤ 1048576 := by scalar_tac
    split
    next h =>
      apply (WP.spec_ok _).mpr
      unfold appendPost appendAdmitted
      rintro ⟨_,h1,_⟩
      scalar_tac
    next h =>
      have hper : 0 < per.val := by scalar_tac
      split
      next h =>
        apply (WP.spec_ok _).mpr
        unfold appendPost appendAdmitted
        rintro ⟨_,_,h1,_⟩
        scalar_tac
      next h =>
        have hpM : per.val ≤ 1048576 := by scalar_tac
        split
        next h =>
          apply (WP.spec_ok _).mpr
          unfold appendPost appendAdmitted
          rintro ⟨_,_,_,h1,_⟩
          scalar_tac
        next h =>
          have htM : total.val ≤ 1048576 := by scalar_tac
          split
          next h =>
            apply (WP.spec_ok _).mpr
            unfold appendPost appendAdmitted
            rintro ⟨_,_,_,_,h1,_⟩
            scalar_tac
          next h =>
            have hcM : cells.val ≤ 1048576 := by scalar_tac
            split
            next h =>
              apply (WP.spec_ok _).mpr
              unfold appendPost appendAdmitted
              rintro ⟨_,_,_,_,_,h1,_⟩
              scalar_tac
            next h =>
              have hcode : plan.code.length ≤ 1048576 := by scalar_tac
              split
              next h =>
                apply (WP.spec_ok _).mpr
                unfold appendPost appendAdmitted
                rintro ⟨_,_,_,_,_,_,h1,_⟩
                scalar_tac
              next h =>
                have hout : plan.outputs.length < cells.val := by scalar_tac
                split
                next h =>
                  apply (WP.spec_ok _).mpr
                  unfold appendPost appendAdmitted
                  rintro ⟨_,_,_,_,_,_,_,h1,_⟩
                  scalar_tac
                next h =>
                  have hb : block.length = per.val := by scalar_tac
                  apply WP.spec_bind (Usize.add_spec (x := inputs) (y := alloc.vec.Vec.len plan.code) (by scalar_tac))
                  intro base hbase
                  have hbase' : base.val = inputs.val+plan.code.length := by scalar_tac
                  apply WP.spec_bind (Usize.add_spec (x := base) (y := per) (by scalar_tac))
                  intro end_ hend
                  have he : end_.val = inputs.val+plan.code.length+per.val := by scalar_tac
                  split
                  next h =>
                    apply (WP.spec_ok _).mpr
                    unfold appendPost appendAdmitted
                    rintro ⟨_,_,_,_,_,_,_,_,h1,_⟩
                    scalar_tac
                  next h =>
                    have hbound : inputs.val+plan.code.length+per.val ≤ total.val := by scalar_tac
                    apply WP.spec_bind (Usize.sub_spec (x := end_) (y := 1#usize) (by scalar_tac))
                    intro idx hidx
                    split
                    next h =>
                      apply (WP.spec_ok _).mpr
                      unfold appendPost appendAdmitted
                      rintro ⟨_,_,_,_,_,_,_,_,_,h1⟩
                      scalar_tac
                    next h =>
                      have hindex : output.val+1 = inputs.val+plan.code.length+per.val := by scalar_tac
                      apply WP.spec_bind (append_loop_spec block plan.code (by omega))
                      intro code hnew
                      apply WP.spec_bind (alloc.vec.Vec.push_spec plan.outputs output (by scalar_tac))
                      intro outputs houtputs
                      exact (WP.spec_ok _).mpr ⟨⟨hin,hper,hpM,htM,hcM,hcode,hout,hb,hbound,hindex⟩,hnew,houtputs⟩

def finishAdmitted {T : Type} (inputs total cells : Nat) (plan : Assembly T) : Prop :=
  inputs ≤ 1048576 ∧ plan.code.length ≤ 1048576 ∧ total ≤ 1048576 ∧ cells ≤ 1048576 ∧
  inputs+plan.code.length = total ∧ plan.outputs.length = cells

def finishPost {T : Type} (inputs total cells : Nat) (plan : Assembly T) (r : Option (Assembly T)) : Prop :=
  match r with
  | none => ¬ finishAdmitted inputs total cells plan
  | some p => finishAdmitted inputs total cells plan ∧ p = plan

theorem finish_spec {T : Type} (inputs total cells : Usize) (plan : Assembly T) :
    finish inputs total cells plan ⦃ r => finishPost inputs.val total.val cells.val plan r ⦄ := by
  unfold finish
  dsimp only
  have hlimit := limit_val
  split
  next h =>
    apply (WP.spec_ok _).mpr
    unfold finishPost finishAdmitted
    rintro ⟨h1,_⟩
    scalar_tac
  next h =>
    have hin : inputs.val ≤ 1048576 := by scalar_tac
    split
    next h =>
      apply (WP.spec_ok _).mpr
      unfold finishPost finishAdmitted
      rintro ⟨_,h1,_⟩
      scalar_tac
    next h =>
      have hcode : plan.code.length ≤ 1048576 := by scalar_tac
      split
      next h =>
        apply (WP.spec_ok _).mpr
        unfold finishPost finishAdmitted
        rintro ⟨_,_,h1,_⟩
        scalar_tac
      next h =>
        have htM : total.val ≤ 1048576 := by scalar_tac
        split
        next h =>
          apply (WP.spec_ok _).mpr
          unfold finishPost finishAdmitted
          rintro ⟨_,_,_,h1,_⟩
          scalar_tac
        next h =>
          have hcM : cells.val ≤ 1048576 := by scalar_tac
          apply WP.spec_bind (Usize.add_spec (x := inputs) (y := alloc.vec.Vec.len plan.code) (by scalar_tac))
          intro end_ hend
          have he : end_.val = inputs.val+plan.code.length := by scalar_tac
          split
          next h =>
            apply (WP.spec_ok _).mpr
            unfold finishPost finishAdmitted
            rintro ⟨_,_,_,_,h1,_⟩
            scalar_tac
          next h =>
            have ht : inputs.val+plan.code.length = total.val := by scalar_tac
            split
            next h =>
              apply (WP.spec_ok _).mpr
              unfold finishPost finishAdmitted
              rintro ⟨_,_,_,_,_,h1⟩
              scalar_tac
            next h =>
              have hc : plan.outputs.length = cells.val := by scalar_tac
              exact (WP.spec_ok _).mpr ⟨⟨hin,hcode,htM,hcM,ht,hc⟩,rfl⟩


-- Compose the actual extracted append/finish operations over a sequence of
-- already-emitted blocks. This is not extraction of the grid/chunk adapter.
abbrev View (T : Type) := List T × List Usize

def view {T : Type} (p : Assembly T) : View T := (p.code.val,p.outputs.val)

def appendRef {T : Type} (inputs per total cells : Nat) (p : View T)
    (block : List T) (output : Usize) : Option (View T) :=
  if inputs ≤ 1048576 ∧ 0 < per ∧ per ≤ 1048576 ∧ total ≤ 1048576 ∧ cells ≤ 1048576 ∧
      p.1.length ≤ 1048576 ∧ p.2.length < cells ∧ block.length = per ∧
      inputs+p.1.length+per ≤ total ∧ output.val+1 = inputs+p.1.length+per then
    some (p.1 ++ block,p.2 ++ [output]) else none

def finishRef {T : Type} (inputs total cells : Nat) (p : View T) : Option (View T) :=
  if inputs ≤ 1048576 ∧ p.1.length ≤ 1048576 ∧ total ≤ 1048576 ∧ cells ≤ 1048576 ∧
      inputs+p.1.length = total ∧ p.2.length = cells then some p else none

theorem append_exact {T : Type} (copy : core.marker.Copy T)
    (inputs per total cells : Usize) (p : Assembly T) (block : Slice T) (out : Usize) :
    append_block copy inputs per total cells p block out ⦃ r =>
      r.map view = appendRef inputs.val per.val total.val cells.val (view p) block.val out ⦄ := by
  apply WP.spec_mono (append_block_spec copy inputs per total cells p block out)
  intro r hr
  cases r with
  | none =>
    change ¬ appendAdmitted inputs.val per.val total.val cells.val p block out.val at hr
    unfold appendRef
    exact (ite_eq_right hr).symm
  | some q =>
    obtain ⟨ha,hc,ho⟩ := hr
    unfold appendRef view
    unfold appendAdmitted at ha
    rw [ite_eq_left ha]
    change some (q.code.val,q.outputs.val) = _
    rw [hc,ho]

theorem finish_exact {T : Type} (inputs total cells : Usize) (p : Assembly T) :
    finish inputs total cells p ⦃ r => r.map view = finishRef inputs.val total.val cells.val (view p) ⦄ := by
  apply WP.spec_mono (finish_spec inputs total cells p)
  intro r hr
  cases r with
  | none =>
    change ¬ finishAdmitted inputs.val total.val cells.val p at hr
    unfold finishRef
    exact (ite_eq_right hr).symm
  | some q =>
    obtain ⟨ha,hq⟩ := hr
    unfold finishRef view
    unfold finishAdmitted at ha
    rw [hq,ite_eq_left ha]
    rfl

noncomputable def compose {T : Type} (copy : core.marker.Copy T) (inputs per total cells : Usize)
    (p : Assembly T) : List (Slice T × Usize) → Result (Option (Assembly T))
  | [] => finish inputs total cells p
  | (block,out)::rest => do
    let q ← append_block copy inputs per total cells p block out
    match q with
    | none => ok none
    | some next => compose copy inputs per total cells next rest

def composeRef {T : Type} (inputs per total cells : Nat) (p : View T) :
    List (List T × Usize) → Option (View T)
  | [] => finishRef inputs total cells p
  | (block,out)::rest => (appendRef inputs per total cells p block out).bind
      (fun q => composeRef inputs per total cells q rest)

theorem compose_exact {T : Type} (copy : core.marker.Copy T) (inputs per total cells : Usize)
    (p : Assembly T) (blocks : List (Slice T × Usize)) :
    compose copy inputs per total cells p blocks ⦃ r => r.map view =
      composeRef inputs.val per.val total.val cells.val (view p)
        (blocks.map (fun b => (b.1.val,b.2))) ⦄ := by
  induction blocks generalizing p with
  | nil => exact finish_exact inputs total cells p
  | cons b rest ih =>
    rcases b with ⟨block,out⟩
    rw [compose,List.map_cons,composeRef]
    apply WP.spec_bind (append_exact copy inputs per total cells p block out)
    intro q hq
    rw [←hq]
    cases q with
    | none => exact (WP.spec_ok _).mpr rfl
    | some next => exact ih next

end AxiomAD.L4Campaign.NativeMatrixAssembly
