import V4NegationGraph
import NativeV4NegationNode
import NativeGuardsProof

namespace AxiomADResearch.NativeV4NegationGraphPlan
open Aeneas Aeneas.Std Result ControlFlow native_guards v4_negation_graph
open NativeV4NegationNode
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Ops := Slice NegationOp
local instance : Inhabited NegationOp := ⟨.Literal 0#u64⟩

/-- Independent finite SSA path semantics. The parity accumulator is a Boolean
    sign, and the relation can only follow strictly earlier registers. -/
inductive Resolves (inputs : Usize) (ops : Ops) : Usize → Bool → Origin → Prop
  | input (r : Usize) (odd : Bool) (h : r.val < inputs.val) :
      Resolves inputs ops r odd ⟨.Input r, odd⟩
  | literal (r : Usize) (odd : Bool) (w : U64)
      (h : inputs.val ≤ r.val) (hb : r.val - inputs.val < ops.length)
      (hr : ops.val[r.val-inputs.val]! = .Literal w) (hf : finite w) :
      Resolves inputs ops r odd ⟨.Literal w, odd⟩
  | neg (r : Usize) (odd : Bool) (p : Usize) (out : Origin)
      (h : inputs.val ≤ r.val) (hb : r.val-inputs.val < ops.length)
      (hr : ops.val[r.val-inputs.val]! = .Neg p) (hp : p.val < r.val)
      (ht : Resolves inputs ops p (!odd) out) : Resolves inputs ops r odd out

theorem resolves_input (inputs : Usize) (ops : Ops) (r : Usize) (odd : Bool)
    (out : Origin) (h : r.val < inputs.val) :
    Resolves inputs ops r odd out ↔ out = ⟨.Input r, odd⟩ := by
  constructor
  · intro hp; cases hp <;> first | rfl | omega
  · rintro rfl; exact .input r odd h

theorem resolves_missing (inputs : Usize) (ops : Ops) (r : Usize) (odd : Bool)
    (out : Origin) (h : inputs.val ≤ r.val) (hb : ops.length ≤ r.val-inputs.val) :
    ¬ Resolves inputs ops r odd out := by
  intro hp; cases hp <;> omega

theorem resolves_literal (inputs : Usize) (ops : Ops) (r : Usize) (odd : Bool)
    (out : Origin) (w : U64) (h : inputs.val ≤ r.val)
    (hb : r.val-inputs.val < ops.length) (hr : ops.val[r.val-inputs.val]! = .Literal w) :
    Resolves inputs ops r odd out ↔ finite w ∧ out = ⟨.Literal w,odd⟩ := by
  constructor
  · intro hp
    cases hp with
    | input _ _ hh => omega
    | literal _ _ u _ _ hrow hf =>
      rw [hr] at hrow; cases hrow; exact ⟨hf,rfl⟩
    | neg _ _ _ _ _ _ hrow _ _ => rw [hr] at hrow; contradiction
  · rintro ⟨hf,rfl⟩; exact .literal r odd w h hb hr hf

theorem resolves_neg (inputs : Usize) (ops : Ops) (r : Usize) (odd : Bool)
    (out : Origin) (p : Usize) (h : inputs.val ≤ r.val)
    (hb : r.val-inputs.val < ops.length) (hr : ops.val[r.val-inputs.val]! = .Neg p) :
    Resolves inputs ops r odd out ↔ p.val < r.val ∧ Resolves inputs ops p (!odd) out := by
  constructor
  · intro hp
    cases hp with
    | input _ _ hh => omega
    | literal _ _ _ _ _ hrow _ => rw [hr] at hrow; contradiction
    | neg _ _ q _ _ _ hrow hq ht =>
      rw [hr] at hrow; cases hrow; exact ⟨hq,ht⟩
  · rintro ⟨hp,ht⟩; exact .neg r odd p out h hb hr hp ht

/-- A total spec for the extracted loop, on every raw descriptor, including
    malformed and out-of-bounds paths. A returned origin is unique. -/
theorem resolve_loop_spec (inputs : Usize) (ops : Ops) (start : Usize) (initialOdd : Bool) :
    resolve_path_loop inputs ops start initialOdd ⦃ r =>
      ∀ o, Resolves inputs ops start initialOdd o ↔ r = some o ⦄ := by
  unfold resolve_path_loop
  apply loop.spec_decr_nat (fun p : Usize × Bool => p.1.val)
    (fun p => ∀ o, Resolves inputs ops start initialOdd o ↔ Resolves inputs ops p.1 p.2 o)
    _ _ _ ?_ (fun _ => Iff.rfl)
  rintro ⟨r,odd⟩ hp
  dsimp only at hp ⊢
  unfold resolve_path_loop.body
  split
  next h =>
    have hb : r.val < inputs.val := h
    apply (WP.spec_ok _).mpr
    intro o; rw [hp o,resolves_input inputs ops r odd o hb]; simp [eq_comm]
  next h =>
    have hg : inputs.val ≤ r.val := by scalar_tac
    apply WP.spec_bind (Usize.sub_spec (x := r) (y := inputs) hg)
    intro i hi
    have hi' : i.val = r.val-inputs.val := by scalar_tac
    dsimp only
    split
    next h =>
      have hb : ops.length ≤ r.val-inputs.val := by scalar_tac
      apply (WP.spec_ok _).mpr
      intro o; rw [hp o]; simp [resolves_missing inputs ops r odd o hg hb]
    next h =>
      have hb : i.val < ops.length := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec ops i hb)
      intro row hrow
      have hr : ops.val[r.val-inputs.val]! = row := by
        rw [← hi',getElem!_pos ops.val i.val hb,hrow]
      have hbound : r.val-inputs.val < ops.length := by omega
      cases row with
      | Literal w =>
        dsimp only
        apply WP.spec_bind (NativeBinary64Refinement.finite_decode w)
        intro f hf
        split
        next ht =>
          have hfin : finite w := by simpa [finite,wordDecode,← hf] using ht
          apply (WP.spec_ok _).mpr
          intro o; rw [hp o,resolves_literal inputs ops r odd o w hg hbound hr]
          simp [hfin,eq_comm]
        next ht =>
          have hfin : ¬ finite w := by simpa [finite,wordDecode,← hf] using ht
          apply (WP.spec_ok _).mpr
          intro o; rw [hp o,resolves_literal inputs ops r odd o w hg hbound hr]
          simp [hfin]
      | Neg p =>
        dsimp only
        split
        next hn =>
          have hnp : ¬ p.val < r.val := by scalar_tac
          apply (WP.spec_ok _).mpr
          intro o; rw [hp o,resolves_neg inputs ops r odd o p hg hbound hr]; simp [hnp]
        next hn =>
          have hlt : p.val < r.val := by scalar_tac
          apply (WP.spec_ok _).mpr
          refine ⟨?_,hlt⟩
          intro o; rw [hp o,resolves_neg inputs ops r odd o p hg hbound hr]; simp [hlt]

theorem resolve_path_spec (inputs : Usize) (ops : Ops) (output : Usize) :
    resolve_path inputs ops output ⦃ r => ∀ o,
      Resolves inputs ops output false o ↔ r = some o ⦄ :=
  resolve_loop_spec inputs ops output false

/-- All rows, not just ancestors of the chosen output, must be valid. -/
def rowValid (inputs : Nat) (i : Nat) (op : NegationOp) : Prop :=
  match op with
  | .Literal w => finite w
  | .Neg p => p.val < inputs+i

def valid (inputs : Usize) (ops : Ops) (output : Usize) : Prop :=
  inputs.val+ops.length ≤ 1000000 ∧ output.val < inputs.val+ops.length ∧
  ∀ i < ops.length, rowValid inputs.val i ops.val[i]!

theorem valid_loop_spec (inputs : Usize) (ops : Ops)
    (hb : inputs.val+ops.length ≤ Usize.max) :
    valid_graph_loop inputs ops 0#usize ⦃ r =>
      r = true ↔ ∀ i < ops.length, rowValid inputs.val i ops.val[i]! ⦄ := by
  unfold valid_graph_loop
  apply loop.spec_decr_nat (fun i : Usize => ops.length-i.val)
    (fun i => i.val ≤ ops.length ∧ ∀ j < i.val, rowValid inputs.val j ops.val[j]!)
    _ _ _ ?_ ⟨by simp,by simp⟩
  intro i hi
  unfold valid_graph_loop.body
  dsimp only
  split
  next h =>
    have hlt : i.val < ops.length := h
    apply WP.spec_bind (Slice.index_usize_spec ops i hlt)
    intro row hr
    have hrow : ops.val[i.val]! = row := by rw [getElem!_pos ops.val i.val hlt,hr]
    have extend : rowValid inputs.val i.val ops.val[i.val]! →
        (do let k ← i+1#usize; ok (cont k : ControlFlow Usize Bool)) ⦃ q =>
          match q with
          | .cont k => (k.val ≤ ops.length ∧ ∀ j < k.val, rowValid inputs.val j ops.val[j]!) ∧
              ops.length-k.val < ops.length-i.val
          | .done b => b = true ↔ ∀ j < ops.length, rowValid inputs.val j ops.val[j]! ⦄ := by
      intro hv
      have hm : i.val+(1#usize).val ≤ Usize.max := by have := ops.property; scalar_tac
      apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) hm)
      intro k hk
      have hk' : k.val=i.val+1 := by scalar_tac
      apply (WP.spec_ok _).mpr
      refine ⟨⟨by omega,?_⟩,by omega⟩
      intro j hj
      by_cases he : j=i.val
      · simpa [he] using hv
      · exact hi.2 j (by omega)
    have reject : ¬ rowValid inputs.val i.val ops.val[i.val]! →
        (false = true ↔ ∀ j < ops.length, rowValid inputs.val j ops.val[j]!) := by
      intro hn; constructor
      · intro hf; contradiction
      · intro hall; exact False.elim (hn (hall _ hlt))
    cases row with
    | Literal w =>
      dsimp only
      apply WP.spec_bind (NativeBinary64Refinement.finite_decode w)
      intro f hf
      split
      next ht =>
        have hfin : finite w := by simpa [finite,wordDecode,← hf] using ht
        apply WP.spec_mono (extend (by simp [hrow,rowValid,hfin]))
        intro q hq; cases q <;> exact hq
      next ht =>
        have hfin : ¬ finite w := by simpa [finite,wordDecode,← hf] using ht
        exact (WP.spec_ok _).mpr (reject (by simpa [hrow,rowValid] using hfin))
    | Neg p =>
      dsimp only
      apply WP.spec_bind (Usize.add_spec (x:=inputs) (y:=i) (by omega))
      intro k hk
      have hk' : k.val=inputs.val+i.val := by scalar_tac
      split
      next hn =>
        have hnp : ¬ p.val < inputs.val+i.val := by scalar_tac
        exact (WP.spec_ok _).mpr (reject (by simpa [hrow,rowValid] using hnp))
      next hn =>
        have hp : p.val < inputs.val+i.val := by scalar_tac
        apply WP.spec_mono (extend (by simp [hrow,rowValid,hp]))
        intro q hq; cases q <;> exact hq
  next h =>
    have hn : ops.length ≤ i.val := by scalar_tac
    apply (WP.spec_ok _).mpr
    simp only [true_iff]
    intro j hj; exact hi.2 j (by omega)

theorem valid_graph_spec (inputs : Usize) (ops : Ops) (output : Usize) :
    valid_graph inputs ops output ⦃ r => r = true ↔ valid inputs ops output ⦄ := by
  unfold valid_graph
  dsimp only
  obtain ⟨o,he,h⟩ := NativeGuards.bounded_add_spec inputs (Slice.len ops)
  rw [he]
  simp only [bind_ok]
  cases o with
  | none =>
    change 1000000 < inputs.val+ops.length at h
    simp [WP.spec_ok,valid,show ¬ inputs.val+ops.length ≤ 1000000 by omega]
  | some n =>
    change n.val=inputs.val+ops.length ∧ inputs.val+ops.length ≤ 1000000 at h
    dsimp only
    split
    next hn =>
      have hn' : ¬ output.val < inputs.val+ops.length := by scalar_tac
      simp [WP.spec_ok,valid,hn']
    next hn =>
      have ho : output.val < inputs.val+ops.length := by scalar_tac
      have hb : inputs.val+ops.length ≤ Usize.max := by scalar_tac
      apply WP.spec_mono (valid_loop_spec inputs ops hb)
      intro b hb'
      simpa [valid,h.2,ho] using hb'

/-- On a globally valid graph, the selected ancestor path necessarily reaches
    either an input or a finite literal; no valid graph can be refused. -/
theorem valid_has_path (inputs : Usize) (ops : Ops) (r : Usize) (odd : Bool)
    (hr : r.val < inputs.val+ops.length)
    (hv : ∀ i < ops.length, rowValid inputs.val i ops.val[i]!) :
    ∃ o, Resolves inputs ops r odd o := by
  by_cases h : r.val < inputs.val
  · exact ⟨_, .input r odd h⟩
  · have hg : inputs.val ≤ r.val := by omega
    have hb : r.val-inputs.val < ops.length := by omega
    have hrow := hv _ hb
    cases he : ops.val[r.val-inputs.val]! with
    | Literal w =>
      exact ⟨_, .literal r odd w hg hb he (by simpa [he,rowValid] using hrow)⟩
    | Neg p =>
      have hp : p.val < r.val := by
        simpa [he,rowValid,show inputs.val+(r.val-inputs.val)=r.val by omega] using hrow
      obtain ⟨o,ho⟩ := valid_has_path inputs ops p (!odd) (by omega) hv
      exact ⟨o,.neg r odd p o hg hb he hp ho⟩
termination_by r.val

theorem resolves_leaf_valid (inputs : Usize) (ops : Ops) (r : Usize) (odd : Bool)
    (o : Origin) (h : Resolves inputs ops r odd o) :
    match o.leaf with
    | .Input i => i.val < inputs.val
    | .Literal w => finite w := by
  induction h with
  | input _ _ h => exact h
  | literal _ _ _ _ _ _ hf => exact hf
  | neg _ _ _ _ _ _ _ _ _ ih => exact ih

end AxiomADResearch.NativeV4NegationGraphPlan
