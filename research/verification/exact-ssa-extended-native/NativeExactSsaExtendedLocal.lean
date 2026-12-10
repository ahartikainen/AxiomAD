import NativeExactSsaExtendedEdges
import NativeExactExtendedPolicy

namespace AxiomADResearch.NativeExactSsaExtendedLocal
open Aeneas Aeneas.Std Result native_guards exact_arithmetic
open NativeExactArithmeticProof NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactExtendedPolicy NativeExactExtendedProof NativeNegateWord NativeBinary64Refinement
open NativeExactDotProof (Pair)
open exact_ssa_extended (Instruction Edge Edges NodeJet)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

instance : Inhabited Instruction := ⟨.Neg 0#usize⟩
instance : Inhabited Edge := ⟨⟨0#usize,(0#u64,0#u64)⟩⟩
instance : Inhabited Edges := ⟨⟨default,none,none⟩⟩

/-- Independent bit-level negation admission, including signed zeros. -/
def negWord (w : U64) : U64 := ⟨flipped w.val,flipped_bounds _ w.hBounds⟩

def negJet (a da : U64) : exact_negation.NegationJet :=
  ⟨negWord a,negWord da,13830554455654793216#u64,0#u64⟩

def NegPolicy (a da : U64) (o : Option exact_negation.NegationJet) : Prop :=
  if (wordDecode a).isSome ∧ (wordDecode da).isSome then o=some (negJet a da) else o=none

theorem neg_functional (a da : U64) : Functional (NegPolicy a da) := by
  intro r s hr hs
  unfold NegPolicy at hr hs
  split at hr <;> rename_i h <;> simp only [h,ite_true,ite_false] at hs <;> exact hr.trans hs.symm

theorem neg_policy_spec (a da : U64) : exact_negation.exact_negation_words a da ⦃ r => NegPolicy a da r ⦄ := by
  unfold exact_negation.exact_negation_words exact_negation.exact_negation_chain_words
  apply WP.spec_bind (show exact_negation.finite a ⦃ r => r = (wordDecode a).isSome ⦄ from finite_decode a)
  intro x hx
  split
  next h =>
    have ha : (wordDecode a).isSome = true := by simpa [hx] using h
    apply WP.spec_bind (show exact_negation.finite da ⦃ r => r = (wordDecode da).isSome ⦄ from finite_decode da)
    intro y hy
    split
    next h =>
      have hd : (wordDecode da).isSome = true := by simpa [hy] using h
      step as ⟨p,hp⟩
      have hp' : p.val = 1 := by scalar_tac
      have hn : p ≠ 0#u64 := by intro e; rw [e] at hp'; contradiction
      simp only [hn,ite_false]
      apply WP.spec_bind (show exact_negation.flip a ⦃ r => r.val=flipped a.val ⦄ from negate_word_spec a)
      intro v hv
      apply WP.spec_bind (show exact_negation.flip da ⦃ r => r.val=flipped da.val ⦄ from negate_word_spec da)
      intro d hd'
      have hv' : v=negWord a := UScalar.eq_of_val_eq hv
      have hd'' : d=negWord da := UScalar.eq_of_val_eq hd'
      simp [WP.spec_ok,NegPolicy,negJet,ha,hd,hv',hd'']
    next h =>
      have hn : (wordDecode da).isSome ≠ true := by simpa [hy] using h
      simp [WP.spec_ok,NegPolicy,hn]
  next h =>
    have hn : (wordDecode a).isSome ≠ true := by simpa [hx] using h
    simp [WP.spec_ok,NegPolicy,hn]

/-- Independent edge ordering and coefficient placement. These definitions
    contain no calls to the extracted dispatcher or local wrappers. -/
def unaryNode (i : Usize) (j : UnaryJet) : NodeJet :=
  ⟨(j.value,j.tangent),⟨⟨i,(j.gradient,j.hvp)⟩,none,none⟩⟩

def binaryNode (l r : Usize) (j : BinaryJet) : NodeJet :=
  ⟨(j.value,j.tangent),⟨⟨l,(j.gradient_a,j.hvp_a)⟩,some ⟨r,(j.gradient_b,j.hvp_b)⟩,none⟩⟩

def fmaNode (l r t : Usize) (j : exact_extended_arithmetic.TernaryJet) : NodeJet :=
  ⟨(j.value,j.tangent),⟨⟨l,(j.gradient_a,j.hvp_a)⟩,some ⟨r,(j.gradient_b,j.hvp_b)⟩,some ⟨t,(j.gradient_c,j.hvp_c)⟩⟩⟩

def negNode (i : Usize) (j : exact_negation.NegationJet) : NodeJet :=
  unaryNode i ⟨j.value,j.tangent,j.gradient,j.hvp⟩

def checkedUnary {α : Type} (tr : List Pair) (i : Usize) (p : U64 → U64 → Option α → Prop)
    (pack : Usize → α → NodeJet) : Option NodeJet → Prop :=
  if i.val < tr.length then RBind (p tr[i.val]!.1 tr[i.val]!.2) (fun j => Return (pack i j))
  else fun o => o=none

def checkedBinary {α : Type} (tr : List Pair) (l r : Usize)
    (p : U64 → U64 → U64 → U64 → Option α → Prop) (pack : Usize → Usize → α → NodeJet) : Option NodeJet → Prop :=
  if l.val < tr.length then if r.val < tr.length then
    RBind (p tr[l.val]!.1 tr[r.val]!.1 tr[l.val]!.2 tr[r.val]!.2) (fun j => Return (pack l r j))
    else fun o => o=none
  else fun o => o=none

def checkedFma (tr : List Pair) (l r t : Usize) : Option NodeJet → Prop :=
  if l.val < tr.length then if r.val < tr.length then if t.val < tr.length then
    RBind (FmaJetPolicy tr[l.val]!.1 tr[r.val]!.1 tr[t.val]!.1 tr[l.val]!.2 tr[r.val]!.2 tr[t.val]!.2) (fun j => Return (fmaNode l r t j))
    else fun o => o=none else fun o => o=none else fun o => o=none

def localPolicy (tr : List Pair) (n : Instruction) : Option NodeJet → Prop :=
  match n with
  | .Add l r => checkedBinary tr l r AddJetPolicy binaryNode
  | .Sub l r => checkedBinary tr l r SubJetPolicy binaryNode
  | .Mul l r => checkedBinary tr l r MulJetPolicy binaryNode
  | .Div l r => checkedBinary tr l r DivJetPolicy binaryNode
  | .Neg i => checkedUnary tr i NegPolicy negNode
  | .Square i => checkedUnary tr i SquarePolicy unaryNode
  | .Reciprocal i => checkedUnary tr i ReciprocalJetPolicy unaryNode
  | .Sqrt i => checkedUnary tr i SqrtJetPolicy unaryNode
  | .Fma l r t => checkedFma tr l r t

theorem checked_unary_functional {α : Type} (tr : List Pair) (i : Usize)
    (p : U64 → U64 → Option α → Prop) (pack : Usize → α → NodeJet)
    (hf : ∀ a d, Functional (p a d)) : Functional (checkedUnary tr i p pack) := by
  unfold checkedUnary
  split
  · exact rbind_functional (hf _ _) (fun _ => return_functional _)
  · intro r s hr hs; exact hr.trans hs.symm

theorem checked_binary_functional {α : Type} (tr : List Pair) (l r : Usize)
    (p : U64 → U64 → U64 → U64 → Option α → Prop) (pack : Usize → Usize → α → NodeJet)
    (hf : ∀ a b da db, Functional (p a b da db)) : Functional (checkedBinary tr l r p pack) := by
  unfold checkedBinary
  split
  · split
    · exact rbind_functional (hf _ _ _ _) (fun _ => return_functional _)
    · intro r s hr hs; exact hr.trans hs.symm
  · intro r s hr hs; exact hr.trans hs.symm

theorem local_functional (tr : List Pair) (n : Instruction) : Functional (localPolicy tr n) := by
  cases n <;> simp only [localPolicy]
  all_goals first
    | exact checked_binary_functional _ _ _ _ _ add_jet_functional
    | exact checked_binary_functional _ _ _ _ _ sub_jet_functional
    | exact checked_binary_functional _ _ _ _ _ mul_jet_functional
    | exact checked_binary_functional _ _ _ _ _ div_jet_functional
    | exact checked_unary_functional _ _ _ _ neg_functional
    | exact checked_unary_functional _ _ _ _ square_jet_functional
    | exact checked_unary_functional _ _ _ _ reciprocal_jet_functional
    | exact checked_unary_functional _ _ _ _ sqrt_jet_functional
    | (unfold checkedFma; split; rotate_left; intro r s hr hs; exact hr.trans hs.symm;
       split; rotate_left; intro r s hr hs; exact hr.trans hs.symm;
       split; rotate_left; intro r s hr hs; exact hr.trans hs.symm;
       exact rbind_functional (fma_jet_functional _ _ _ _ _ _) (fun _ => return_functional _))

theorem read_pair (tr : Slice Pair) (i : Usize) (h : i.val < tr.length) :
    Slice.index_usize tr i ⦃ r => r=tr.val[i.val]! ⦄ := by
  apply WP.spec_mono (Slice.index_usize_spec tr i h)
  intro r hr
  simpa only [getElem!_pos tr.val i.val h] using hr

theorem local_spec (tr : Slice Pair) (n : Instruction) :
    exact_ssa_extended.local tr n ⦃ r => localPolicy tr.val n r ⦄ := by
  cases n <;> simp only [exact_ssa_extended.local,localPolicy]
  case Add l r =>
    unfold checkedBinary
    split
    next h =>
      have hb : ¬ l.val < tr.val.length := by scalar_tac
      simp [WP.spec_ok,hb]
    next h =>
      have hl : l.val < tr.val.length := by scalar_tac
      split
      next h =>
        have hr : ¬ r.val < tr.val.length := by scalar_tac
        simp [WP.spec_ok,hl,hr]
      next h =>
        have hr : r.val < tr.val.length := by scalar_tac
        apply WP.spec_bind (read_pair tr l hl)
        intro a ha
        apply WP.spec_bind (read_pair tr r hr)
        intro b hb
        apply WP.spec_bind (add_policy_spec a.1 b.1 a.2 b.2)
        intro o ho
        rw [ha,hb] at ho
        cases o with
        | none => exact (WP.spec_ok _).mpr (by simp only [hl,hr,ite_true]; exact ⟨none,ho,rfl⟩)
        | some z =>
          dsimp only
          apply WP.spec_bind (show exact_ssa_extended.binary l r z ⦃ w => w=binaryNode l r z ⦄ from (WP.spec_ok _).mpr rfl)
          intro w hw
          subst w
          apply (WP.spec_ok _).mpr
          simp only [hl,hr,ite_true]
          exact ⟨some z,ho,rfl⟩
  case Sub l r =>
    unfold checkedBinary
    split
    next h =>
      have hb : ¬ l.val < tr.val.length := by scalar_tac
      simp [WP.spec_ok,hb]
    next h =>
      have hl : l.val < tr.val.length := by scalar_tac
      split
      next h =>
        have hr : ¬ r.val < tr.val.length := by scalar_tac
        simp [WP.spec_ok,hl,hr]
      next h =>
        have hr : r.val < tr.val.length := by scalar_tac
        apply WP.spec_bind (read_pair tr l hl)
        intro a ha
        apply WP.spec_bind (read_pair tr r hr)
        intro b hb
        apply WP.spec_bind (sub_policy_spec a.1 b.1 a.2 b.2)
        intro o ho
        rw [ha,hb] at ho
        cases o with
        | none => exact (WP.spec_ok _).mpr (by simp only [hl,hr,ite_true]; exact ⟨none,ho,rfl⟩)
        | some z =>
          dsimp only
          apply WP.spec_bind (show exact_ssa_extended.binary l r z ⦃ w => w=binaryNode l r z ⦄ from (WP.spec_ok _).mpr rfl)
          intro w hw
          subst w
          apply (WP.spec_ok _).mpr
          simp only [hl,hr,ite_true]
          exact ⟨some z,ho,rfl⟩
  case Mul l r =>
    unfold checkedBinary
    split
    next h =>
      have hb : ¬ l.val < tr.val.length := by scalar_tac
      simp [WP.spec_ok,hb]
    next h =>
      have hl : l.val < tr.val.length := by scalar_tac
      split
      next h =>
        have hr : ¬ r.val < tr.val.length := by scalar_tac
        simp [WP.spec_ok,hl,hr]
      next h =>
        have hr : r.val < tr.val.length := by scalar_tac
        apply WP.spec_bind (read_pair tr l hl)
        intro a ha
        apply WP.spec_bind (read_pair tr r hr)
        intro b hb
        apply WP.spec_bind (mul_policy_spec a.1 b.1 a.2 b.2)
        intro o ho
        rw [ha,hb] at ho
        cases o with
        | none => exact (WP.spec_ok _).mpr (by simp only [hl,hr,ite_true]; exact ⟨none,ho,rfl⟩)
        | some z =>
          dsimp only
          apply WP.spec_bind (show exact_ssa_extended.binary l r z ⦃ w => w=binaryNode l r z ⦄ from (WP.spec_ok _).mpr rfl)
          intro w hw
          subst w
          apply (WP.spec_ok _).mpr
          simp only [hl,hr,ite_true]
          exact ⟨some z,ho,rfl⟩
  case Neg i =>
    unfold checkedUnary
    split
    next h =>
      have hb : ¬ i.val < tr.val.length := by scalar_tac
      simp [WP.spec_ok,hb]
    next h =>
      have hi : i.val < tr.val.length := by scalar_tac
      apply WP.spec_bind (read_pair tr i hi)
      intro a ha
      apply WP.spec_bind (neg_policy_spec a.1 a.2)
      intro o ho
      rw [ha] at ho
      cases o with
      | none => exact (WP.spec_ok _).mpr (by simp only [hi,ite_true]; exact ⟨none,ho,rfl⟩)
      | some z =>
        dsimp only
        apply WP.spec_bind (show exact_ssa_extended.unary i ⟨z.value,z.tangent,z.gradient,z.hvp⟩ ⦃ r => r=negNode i z ⦄ from (WP.spec_ok _).mpr rfl)
        intro w hw
        subst w
        apply (WP.spec_ok _).mpr
        simp only [hi,ite_true]
        exact ⟨some z,ho,rfl⟩
  case Square i =>
    unfold checkedUnary
    split
    next h =>
      have hb : ¬ i.val < tr.val.length := by scalar_tac
      simp [WP.spec_ok,hb]
    next h =>
      have hi : i.val < tr.val.length := by scalar_tac
      apply WP.spec_bind (read_pair tr i hi)
      intro a ha
      apply WP.spec_bind (square_policy_spec a.1 a.2)
      intro o ho
      rw [ha] at ho
      cases o with
      | none => exact (WP.spec_ok _).mpr (by simp only [hi,ite_true]; exact ⟨none,ho,rfl⟩)
      | some z =>
        dsimp only
        apply WP.spec_bind (show exact_ssa_extended.unary i z ⦃ r => r=unaryNode i z ⦄ from (WP.spec_ok _).mpr rfl)
        intro w hw
        subst w
        apply (WP.spec_ok _).mpr
        simp only [hi,ite_true]
        exact ⟨some z,ho,rfl⟩
  case Reciprocal i =>
    unfold checkedUnary
    split
    next h =>
      have hb : ¬ i.val < tr.val.length := by scalar_tac
      simp [WP.spec_ok,hb]
    next h =>
      have hi : i.val < tr.val.length := by scalar_tac
      apply WP.spec_bind (read_pair tr i hi)
      intro a ha
      apply WP.spec_bind (reciprocal_policy_spec a.1 a.2)
      intro o ho
      rw [ha] at ho
      cases o with
      | none => exact (WP.spec_ok _).mpr (by simp only [hi,ite_true]; exact ⟨none,ho,rfl⟩)
      | some z =>
        dsimp only
        apply WP.spec_bind (show exact_ssa_extended.unary i z ⦃ r => r=unaryNode i z ⦄ from (WP.spec_ok _).mpr rfl)
        intro w hw
        subst w
        apply (WP.spec_ok _).mpr
        simp only [hi,ite_true]
        exact ⟨some z,ho,rfl⟩
  case Div l r =>
    unfold checkedBinary
    split
    next h =>
      have hb : ¬ l.val < tr.val.length := by scalar_tac
      simp [WP.spec_ok,hb]
    next h =>
      have hl : l.val < tr.val.length := by scalar_tac
      split
      next h =>
        have hr : ¬ r.val < tr.val.length := by scalar_tac
        simp [WP.spec_ok,hl,hr]
      next h =>
        have hr : r.val < tr.val.length := by scalar_tac
        apply WP.spec_bind (read_pair tr l hl)
        intro a ha
        apply WP.spec_bind (read_pair tr r hr)
        intro b hb
        apply WP.spec_bind (div_policy_spec a.1 b.1 a.2 b.2)
        intro o ho
        rw [ha,hb] at ho
        cases o with
        | none => exact (WP.spec_ok _).mpr (by simp only [hl,hr,ite_true]; exact ⟨none,ho,rfl⟩)
        | some z =>
          dsimp only
          apply WP.spec_bind (show exact_ssa_extended.binary l r z ⦃ w => w=binaryNode l r z ⦄ from (WP.spec_ok _).mpr rfl)
          intro w hw
          subst w
          apply (WP.spec_ok _).mpr
          simp only [hl,hr,ite_true]
          exact ⟨some z,ho,rfl⟩
  case Fma l r t =>
    unfold checkedFma
    split
    next h =>
      have hb : ¬ l.val < tr.val.length := by scalar_tac
      simp [WP.spec_ok,hb]
    next h =>
      have hl : l.val < tr.val.length := by scalar_tac
      split
      next h =>
        have hr : ¬ r.val < tr.val.length := by scalar_tac
        simp [WP.spec_ok,hl,hr]
      next h =>
        have hr : r.val < tr.val.length := by scalar_tac
        split
        next h =>
          have ht : ¬ t.val < tr.val.length := by scalar_tac
          simp [WP.spec_ok,hl,hr,ht]
        next h =>
          have ht : t.val < tr.val.length := by scalar_tac
          apply WP.spec_bind (read_pair tr l hl)
          intro a ha
          apply WP.spec_bind (read_pair tr r hr)
          intro b hb
          apply WP.spec_bind (read_pair tr t ht)
          intro c hc
          apply WP.spec_bind (fma_jet_policy_spec a.1 b.1 c.1 a.2 b.2 c.2)
          intro o ho
          rw [ha,hb,hc] at ho
          cases o with
          | none => exact (WP.spec_ok _).mpr (by simp only [hl,hr,ht,ite_true]; exact ⟨none,ho,rfl⟩)
          | some z =>
            simp only [exact_ssa_extended.unary,bind_tc_ok]
            simp only [WP.spec_ok,hl,hr,ht,ite_true]
            exact ⟨some z,ho,rfl⟩
  case Sqrt i =>
    unfold checkedUnary
    split
    next h =>
      have hb : ¬ i.val < tr.val.length := by scalar_tac
      simp [WP.spec_ok,hb]
    next h =>
      have hi : i.val < tr.val.length := by scalar_tac
      apply WP.spec_bind (read_pair tr i hi)
      intro a ha
      apply WP.spec_bind (sqrt_jet_policy_spec a.1 a.2)
      intro o ho
      rw [ha] at ho
      cases o with
      | none => exact (WP.spec_ok _).mpr (by simp only [hi,ite_true]; exact ⟨none,ho,rfl⟩)
      | some z =>
        dsimp only
        apply WP.spec_bind (show exact_ssa_extended.unary i z ⦃ r => r=unaryNode i z ⦄ from (WP.spec_ok _).mpr rfl)
        intro w hw
        subst w
        apply (WP.spec_ok _).mpr
        simp only [hi,ite_true]
        exact ⟨some z,ho,rfl⟩

/-- Complete local admission, without caller hypotheses about indices, domains
    or success. Subsequent proofs separately establish the classical calculus. -/
theorem local_complete (tr : Slice Pair) (n : Instruction) :
    CompletePolicyRefinement (exact_ssa_extended.local tr n) (localPolicy tr.val n) (fun _ => True) :=
  complete_policy_refinement (WP.spec_mono (local_spec tr n) (fun _ h => ⟨h,True.intro⟩)) (local_functional tr.val n)

end AxiomADResearch.NativeExactSsaExtendedLocal
