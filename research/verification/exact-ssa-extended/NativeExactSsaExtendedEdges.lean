import ExactSsaExtended
import NativeExactSsaReverseProof

namespace AxiomADResearch.NativeExactSsaExtendedEdges
open Aeneas Aeneas.Std Result native_guards exact_ssa_extended
open NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof
open NativeExactSsaForwardProof NativeExactSsaReverseProof
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem product_spec (a b : Pair) : product a b ⦃ r => binaryPolicy 2#u8 a b r ⦄ := by
  rcases a with ⟨a,da⟩
  rcases b with ⟨b,db⟩
  unfold product
  simp only [binaryPolicy,NativeExactMatvecGraphProof.nodePolicy,show (2#u8).val=2 from rfl,
    show (2:Nat) ≤ 2 from le_rfl,show (2:Nat) ≠ 0 by decide,show (2:Nat) ≠ 1 by decide,ite_true,ite_false]
  apply WP.spec_bind (mul_policy_spec a b da db)
  intro o ho
  cases o with
  | none => exact (WP.spec_ok _).mpr ⟨none,ho,rfl⟩
  | some z => exact (WP.spec_ok _).mpr ⟨some z,ho,rfl⟩

theorem sum_spec (a b : Pair) : sum a b ⦃ r => binaryPolicy 0#u8 a b r ⦄ := by
  rcases a with ⟨a,da⟩
  rcases b with ⟨b,db⟩
  unfold sum
  simp only [binaryPolicy,NativeExactMatvecGraphProof.nodePolicy,show (0#u8).val=0 from rfl,Nat.zero_le,ite_true]
  apply WP.spec_bind (add_policy_spec a b da db)
  intro o ho
  cases o with
  | none => exact (WP.spec_ok _).mpr ⟨none,ho,rfl⟩
  | some z => exact (WP.spec_ok _).mpr ⟨some z,ho,rfl⟩

/-- Independent ordered edge policy. The target is checked after the product,
    and any accepted write replaces exactly one list element. -/
def accumulation (adj : List Pair) (edge : Edge) (seed : Pair) : Option (List Pair) → Prop :=
  RBind (binaryPolicy 2#u8 seed edge.coefficient) (fun v =>
    if edge.target.val < adj.length then
      RBind (binaryPolicy 0#u8 adj[edge.target.val]! v) (fun p => Return (adj.set edge.target.val p))
    else fun o => o=none)

theorem accumulation_functional (adj : List Pair) (edge : Edge) (seed : Pair) :
    Functional (accumulation adj edge seed) := by
  unfold accumulation
  apply rbind_functional (binary_functional _ _ _)
  intro v
  split
  · exact rbind_functional (binary_functional _ _ _) (fun _ => return_functional _)
  · intro r s hr hs; exact hr.trans hs.symm

theorem accumulation_length (adj out : List Pair) (edge : Edge) (seed : Pair)
    (h : accumulation adj edge seed (some out)) : out.length = adj.length := by
  obtain ⟨v,hv,h⟩ := h
  cases v with
  | none => contradiction
  | some v =>
    dsimp only at h
    split at h
    next =>
      obtain ⟨p,hp,h⟩ := h
      cases p with
      | none => contradiction
      | some p =>
        have he : out=adj.set edge.target.val p := Option.some.inj h
        simp [he]
    next => contradiction

theorem accumulate_spec (adj : Tape) (edge : Edge) (seed : Pair) :
    accumulate adj edge seed ⦃ r => accumulation adj.val edge seed (r.map (fun v => v.val)) ⦄ := by
  unfold accumulate
  apply WP.spec_bind (product_spec seed edge.coefficient)
  intro o ho
  cases o with
  | none => exact (WP.spec_ok _).mpr ⟨none,ho,rfl⟩
  | some v =>
    dsimp only
    split
    next h =>
      have hb : ¬ edge.target.val < adj.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨some v,ho,by simp [hb]⟩
    next h =>
      have hb : edge.target.val < adj.length := by scalar_tac
      apply WP.spec_bind (vec_read adj edge.target hb)
      intro p hp
      apply WP.spec_bind (sum_spec p v)
      intro u hu
      rw [hp] at hu
      have hb' : edge.target.val < adj.val.length := hb
      cases u with
      | none => exact (WP.spec_ok _).mpr ⟨some v,ho,by simp only [hb',ite_true]; exact ⟨none,hu,rfl⟩⟩
      | some u =>
        apply WP.spec_bind (vec_write adj edge.target hb)
        intro back hback
        have he : (back.2 u).val = adj.val.set edge.target.val u := by
          rw [hback]; exact alloc.vec.Vec.set_val_eq _ _ _
        exact (WP.spec_ok _).mpr ⟨some v,ho,by simp only [hb',ite_true]; exact ⟨some u,hu,congrArg some he⟩⟩

/-- Optional second and third edges run in order, even when indices alias. -/
def optionalEdge (adj : List Pair) (edge : Option Edge) (seed : Pair) : Option (List Pair) → Prop :=
  match edge with
  | none => Return adj
  | some e => accumulation adj e seed

def nodePolicy (adj : List Pair) (edges : Edges) (seed : Pair) : Option (List Pair) → Prop :=
  RBind (accumulation adj edges.first seed) (fun u =>
    RBind (optionalEdge u edges.second seed) (fun v => optionalEdge v edges.third seed))

theorem optional_functional (adj : List Pair) (edge : Option Edge) (seed : Pair) :
    Functional (optionalEdge adj edge seed) := by
  cases edge with
  | none => exact return_functional _
  | some e => exact accumulation_functional adj e seed

theorem node_functional (adj : List Pair) (edges : Edges) (seed : Pair) :
    Functional (nodePolicy adj edges seed) :=
  rbind_functional (accumulation_functional adj edges.first seed) (fun u =>
    rbind_functional (optional_functional u edges.second seed) (fun v => optional_functional v edges.third seed))

theorem reverse_node_spec (adj : Tape) (edges : Edges) (seed : Pair) :
    reverse_node adj edges seed ⦃ r => nodePolicy adj.val edges seed (r.map (fun v => v.val)) ⦄ := by
  unfold reverse_node
  apply WP.spec_bind (accumulate_spec adj edges.first seed)
  intro o ho
  cases o with
  | none => exact (WP.spec_ok _).mpr ⟨none,ho,rfl⟩
  | some u =>
    cases hs : edges.second with
    | none =>
      cases ht : edges.third with
      | none => exact (WP.spec_ok _).mpr ⟨some u.val,ho,some u.val,by simp [optionalEdge,hs,Return],by simp [optionalEdge,ht,Return]⟩
      | some e =>
        apply WP.spec_bind (accumulate_spec u e seed)
        intro o ho'
        cases o with
        | none => exact (WP.spec_ok _).mpr ⟨some u.val,ho,some u.val,by simp [optionalEdge,hs,Return],by simpa [optionalEdge,ht] using ho'⟩
        | some v => exact (WP.spec_ok _).mpr ⟨some u.val,ho,some u.val,by simp [optionalEdge,hs,Return],by simpa [optionalEdge,ht] using ho'⟩
    | some e =>
      apply WP.spec_bind (accumulate_spec u e seed)
      intro o ho'
      cases o with
      | none => exact (WP.spec_ok _).mpr ⟨some u.val,ho,none,by simpa [optionalEdge,hs] using ho',rfl⟩
      | some v =>
        cases ht : edges.third with
        | none => exact (WP.spec_ok _).mpr ⟨some u.val,ho,some v.val,by simpa [optionalEdge,hs] using ho',by simp [optionalEdge,ht,Return]⟩
        | some e' =>
          apply WP.spec_bind (accumulate_spec v e' seed)
          intro o ho''
          cases o with
          | none => exact (WP.spec_ok _).mpr ⟨some u.val,ho,some v.val,by simpa [optionalEdge,hs] using ho',by simpa [optionalEdge,ht] using ho''⟩
          | some w => exact (WP.spec_ok _).mpr ⟨some u.val,ho,some v.val,by simpa [optionalEdge,hs] using ho',by simpa [optionalEdge,ht] using ho''⟩

end AxiomADResearch.NativeExactSsaExtendedEdges
