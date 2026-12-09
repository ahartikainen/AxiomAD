import NativeV4NegationGraphPlan

namespace AxiomADResearch.NativeV4NegationProjection
open Aeneas Aeneas.Std Result ControlFlow native_guards v4_negation_graph
open NativeV4NegationGraphPlan NativeV4NegationNode
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The order is that of the public active-input list, not ancestor order. -/
def countPrefix (a : Slice Bool) (i : Nat) : Nat := (a.val.take i).count true

def coordinatePrefix (a : Slice Bool) (selected : Option Usize) (i : Nat) : Option Nat :=
  match selected with
  | none => none
  | some j => if j.val < i ∧ a.val[j.val]! = true then some (countPrefix a j.val) else none

theorem countPrefix_le (a : Slice Bool) (i : Nat) : countPrefix a i ≤ i := by
  have h := List.count_le_length (a:=true) (l:=a.val.take i)
  unfold countPrefix
  rw [List.length_take] at h
  omega

theorem countPrefix_succ (a : Slice Bool) (i : Nat) (hi : i < a.length) :
    countPrefix a (i+1) = countPrefix a i + if a.val[i]! then 1 else 0 := by
  unfold countPrefix
  rw [List.take_succ_eq_append_getElem hi,List.count_append,getElem!_pos a.val i hi]
  cases a.val[i] <;> simp

theorem coordinatePrefix_succ (a : Slice Bool) (selected : Option Usize) (i : Usize) :
    coordinatePrefix a selected (i.val+1) =
      if a.val[i.val]! = true ∧ selected = some i then some (countPrefix a i.val)
      else coordinatePrefix a selected i.val := by
  cases selected with
  | none => simp [coordinatePrefix]
  | some j =>
    by_cases he : j=i
    · subst j; simp [coordinatePrefix]
    · have hne : j.val ≠ i.val := by intro h; exact he (by scalar_tac)
      have hiff : j.val < i.val+1 ↔ j.val < i.val := by omega
      simp [coordinatePrefix,he,hiff]

def projectionInvariant (a : Slice Bool) (selected : Option Usize)
    (i count : Usize) (coordinate : Option Usize) : Prop :=
  i.val ≤ a.length ∧ count.val = countPrefix a i.val ∧
  coordinate.map (fun v => v.val) = coordinatePrefix a selected i.val

def projectionPost (a : Slice Bool) (selected : Option Usize) (r : Usize × Option Usize) : Prop :=
  r.1.val = countPrefix a a.length ∧
    r.2.map (fun v => v.val) = coordinatePrefix a selected a.length

private theorem projection_loop_spec (a : Slice Bool) (selected : Option Usize) :
    active_projection_loop a selected 0#usize 0#usize none ⦃ r => projectionPost a selected r ⦄ := by
  unfold active_projection_loop
  apply loop.spec_decr_nat
    (fun p : Option Usize × Usize × Usize × Option Usize => a.length-p.2.1.val)
    (fun p => p.1=selected ∧ projectionInvariant a selected p.2.1 p.2.2.1 p.2.2.2)
    _ _ _ ?_ (by cases selected <;> simp [projectionInvariant,countPrefix,coordinatePrefix])
  rintro ⟨sel,i,count,coord⟩ ⟨rfl,hi,hcount,hcoord⟩
  dsimp only at hi hcount hcoord ⊢
  unfold active_projection_loop.body
  dsimp only
  split
  next h =>
    have hb : i.val < a.length := h
    apply WP.spec_bind (Slice.index_usize_spec a i hb)
    intro b he
    have hb' : a.val[i.val]! = b := by rw [getElem!_pos a.val i.val hb,he]
    have hc := countPrefix_succ a i.val hb
    have hd := coordinatePrefix_succ a sel i
    rw [hb'] at hc hd
    have hm : count.val+(1#usize).val ≤ Usize.max := by
      have := countPrefix_le a i.val
      have := a.property
      scalar_tac
    have hi' : i.val+(1#usize).val ≤ Usize.max := by have := a.property; scalar_tac
    apply WP.spec_bind (Pₘ := fun q : Option Usize × Usize × Option Usize =>
        q.1=sel ∧ q.2.1.val=countPrefix a (i.val+1) ∧
          q.2.2.map (fun v => v.val)=coordinatePrefix a sel (i.val+1))
    · split
      next ht =>
        apply WP.spec_bind (Pₘ := fun d => d.map (fun v : Usize => v.val) = coordinatePrefix a sel (i.val+1))
        · cases sel with
          | none => simp [WP.spec_ok,hd,hcoord]
          | some j =>
            dsimp only
            split
            next he => subst j; simp [WP.spec_ok,hd,ht,hcount]
            next hn => simp [WP.spec_ok,hd,ht,hn,hcoord]
        · intro d hd'
          apply WP.spec_bind (Usize.add_spec (x:=count) (y:=1#usize) hm)
          intro c hcc
          have hv : c.val=count.val+1 := by scalar_tac
          simp [WP.spec_ok,hv,hcount,hc,ht,hd']
      next hf =>
        simp [WP.spec_ok,hc,hd,hf,hcount,hcoord]
    · rintro ⟨s,c,d⟩ ⟨hs,hcc,hdd⟩
      dsimp only at hs hcc hdd ⊢
      subst s
      apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) hi')
      intro k hk
      have hk' : k.val=i.val+1 := by scalar_tac
      apply (WP.spec_ok _).mpr
      dsimp only
      refine ⟨⟨rfl,?_⟩,by omega⟩
      exact ⟨by omega,by simpa [hk'] using hcc,by simpa [hk'] using hdd⟩
  next h =>
    have he : i.val=a.length := by scalar_tac
    exact (WP.spec_ok _).mpr ⟨by simpa [he] using hcount,by simpa [he] using hcoord⟩

theorem active_projection_spec (a : Slice Bool) (selected : Option Usize) :
    active_projection a selected ⦃ r => projectionPost a selected r ⦄ :=
  projection_loop_spec a selected

theorem countPrefix_mono (a : Slice Bool) (i j : Nat) (hij : i ≤ j)
    (hj : j ≤ a.length) : countPrefix a i ≤ countPrefix a j := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i; rfl
  | succ j ih =>
    by_cases he : i=j+1
    · rw [he]
    · have h := ih (by omega) (by omega)
      rw [countPrefix_succ a j (by omega)]
      omega

theorem selected_coordinate_bound (a : Slice Bool) (selected : Option Usize) (c : Nat)
    (h : coordinatePrefix a selected a.length = some c) : c < countPrefix a a.length := by
  cases selected with
  | none => simp [coordinatePrefix] at h
  | some j =>
    unfold coordinatePrefix at h
    dsimp only at h
    split at h
    next hj =>
      cases h
      have hm := countPrefix_mono a (j.val+1) a.length (by omega) (by omega)
      rw [countPrefix_succ a j.val hj.1,hj.2] at hm
      simp at hm
      omega
    next hj => contradiction

def selectedInput (o : Origin) : Option Usize :=
  match o.leaf with
  | .Input i => some i
  | .Literal _ => none

/-- The selected leaf, exact sign parity and public active-input order are
    independently characterized; no arena allocation or receipt is involved. -/
def planMatches (a : Slice Bool) (ops : Ops) (output : Usize) (p : NegationPlan) : Prop :=
  Resolves (Slice.len a) ops output false p.origin ∧
  p.input_count.val = a.length ∧
  p.active_count.val = countPrefix a a.length ∧
  p.coordinate.map (fun v => v.val) = coordinatePrefix a (selectedInput p.origin) a.length

def preparePost (a : Slice Bool) (ops : Ops) (output : Usize) (r : Option NegationPlan) : Prop :=
  match r with
  | none => ¬ valid (Slice.len a) ops output
  | some p => valid (Slice.len a) ops output ∧ planMatches a ops output p

theorem prepare_spec (a : Slice Bool) (ops : Ops) (output : Usize) :
    prepare a ops output ⦃ r => preparePost a ops output r ⦄ := by
  unfold prepare
  dsimp only
  apply WP.spec_bind (valid_graph_spec (Slice.len a) ops output)
  intro b hb
  split
  next ht =>
    have hv := hb.mp ht
    apply WP.spec_bind (resolve_path_spec (Slice.len a) ops output)
    intro origin ho
    cases origin with
    | none =>
      obtain ⟨o,hr⟩ := valid_has_path (Slice.len a) ops output false hv.2.1 hv.2.2
      have hh := (ho o).mp hr
      contradiction
    | some o =>
      have hr := (ho o).mpr rfl
      dsimp only
      apply WP.spec_bind (Pₘ := fun q : Leaf × Option Usize =>
        q.1 = o.leaf ∧ q.2=selectedInput o)
      · cases hleaf : o.leaf <;> simp [WP.spec_ok,selectedInput,hleaf]
      · rintro ⟨l,s⟩ ⟨hl,hs⟩
        dsimp only at hl hs ⊢
        subst l; subst s
        apply WP.spec_bind (active_projection_spec a (selectedInput o))
        rintro ⟨c,j⟩ hp
        exact (WP.spec_ok _).mpr ⟨hv,hr,Slice.len_val a,hp.1,hp.2⟩
  next hf =>
    exact (WP.spec_ok _).mpr (fun h => hf (hb.mpr h))

end AxiomADResearch.NativeV4NegationProjection
