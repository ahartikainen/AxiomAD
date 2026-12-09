import NativeExactArithmeticAdmission

namespace AxiomADResearch.NativeExactArithmeticPolicyUnique
open Aeneas Aeneas.Std Result native_guards exact_arithmetic NativeExactArithmeticProof
open NativeExactArithmeticCalculus NativeExactArithmeticAdmission NativeBinary64Cells NativeBinary64Scale NativeBinary64Arithmetic
open NativeBinary64Rounding NativeNegateWord
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def Functional {α : Type} (p : α → Prop) : Prop := ∀ r s, p r → p s → r = s

theorem parts_functional (w : Nat) : Functional (partsPost w) := by
  intro r s hr hs
  cases r with
  | none =>
    cases s with
    | none => rfl
    | some y => simp only [partsPost] at hr hs; exact False.elim (hs.1 hr)
  | some x =>
    cases s with
    | none => simp only [partsPost] at hr hs; exact False.elim (hr.1 hs)
    | some y =>
      simp only [partsPost] at hr hs
      have hn : x.negative = y.negative := hr.2.1.trans hs.2.1.symm
      have hc : x.coefficient = y.coefficient := UScalar.eq_of_val_eq (hr.2.2.1.trans hs.2.2.1.symm)
      have hp : x.power = y.power := UScalar.eq_of_val_eq (hr.2.2.2.trans hs.2.2.2.symm)
      cases x; cases y; simp_all

theorem ratio_functional (n p d shift : Nat) (negative : Bool) : Functional (RatioPolicy n p d shift negative) := by
  intro r s hr hs
  by_cases hv : validRatio d shift
  · have hr' : RatioPost n p d shift negative r := by simpa only [RatioPolicy, ite_eq_left hv] using hr
    have hs' : RatioPost n p d shift negative s := by simpa only [RatioPolicy, ite_eq_left hv] using hs
    clear hr hs
    rename' hr' => hr, hs' => hs
    cases r with
    | none =>
      cases s with
      | none => rfl
      | some v => obtain ⟨k,hk,_⟩ := hs; exact False.elim (hr ⟨k,hk⟩)
    | some u =>
      cases s with
      | none => obtain ⟨k,hk,_⟩ := hr; exact False.elim (hs ⟨k,hk⟩)
      | some v =>
        obtain ⟨k,hk,hu⟩ := hr
        obtain ⟨l,hl,hv'⟩ := hs
        have he : k = l := (ratioAt_strictMono d shift hv.1).injective (hk.2.symm.trans hl.2)
        subst l
        exact congrArg some (UScalar.eq_of_val_eq (hu.trans hv'.symm))
  · simp [RatioPolicy,hv] at hr hs
    exact hr.trans hs.symm

theorem coefficient_rejection_conflict (a b : Nat) (an bn : Bool) (v : Bool × U128)
    (hr : coefficientPost a b an bn none) (hs : coefficientPost a b an bn (some v)) : False := by
  obtain ⟨he,hmax⟩ := hr
  subst bn
  obtain ⟨sn,c⟩ := v
  have hc : c.val ≤ U128.max := by rw [U128.max_eq]; exact U128.le_max c
  have hv := hs.1
  cases an <;> cases sn <;> simp [signedCoeff] at hv <;> omega

theorem coefficient_functional (a b : Nat) (an bn : Bool) : Functional (coefficientPost a b an bn) := by
  intro r s hr hs
  cases r with
  | none =>
    cases s with
    | none => rfl
    | some v => exact False.elim (coefficient_rejection_conflict a b an bn v hr hs)
  | some u =>
    cases s with
    | none => exact False.elim (coefficient_rejection_conflict a b an bn u hs hr)
    | some v =>
      obtain ⟨sn,c⟩ := u
      obtain ⟨tn,d⟩ := v
      have he := hr.1.trans hs.1.symm
      have hzc := hr.2
      have hzd := hs.2
      have hc : c.val = d.val := by cases sn <;> cases tn <;> simp [signedCoeff] at he <;> omega
      have hsign : sn = tn := by
        by_contra hn
        have hz : c.val = 0 := by cases sn <;> cases tn <;> simp [signedCoeff] at he hn <;> omega
        exact hn ((hzc hz).trans (hzd (hc.symm.trans hz)).symm)
      have hcd : c = d := UScalar.eq_of_val_eq hc
      subst tn; subst d; rfl

theorem aligned_functional (a b : BinaryParts) (ac bc p : Nat) : Functional (AlignedPolicy a b ac bc p) := by
  intro r s hr hs
  by_cases hv : U128.max < ac ∨ U128.max < bc
  · simp [AlignedPolicy,hv] at hr hs
    exact hr.trans hs.symm
  · simp only [AlignedPolicy,hv,ite_false] at hr hs
    cases r with
    | none =>
      cases s with
      | none => rfl
      | some y => exact False.elim (coefficient_rejection_conflict ac bc a.negative b.negative (y.negative,y.coefficient) hr hs.2)
    | some x =>
      cases s with
      | none => exact False.elim (coefficient_rejection_conflict ac bc a.negative b.negative (x.negative,x.coefficient) hs hr.2)
      | some y =>
        have h := coefficient_functional ac bc a.negative b.negative _ _ hr.2 hs.2
        have hn := congrArg Prod.fst (Option.some.inj h)
        have hc := congrArg Prod.snd (Option.some.inj h)
        have hp : x.power = y.power := UScalar.eq_of_val_eq (hr.1.trans hs.1.symm)
        cases x; cases y; simp_all

theorem sum_functional (a b : BinaryParts) : Functional (SumPolicy a b) := by
  intro r s hr hs
  by_cases ha : a.coefficient.val = 0 <;> by_cases hb : b.coefficient.val = 0
  · simp [SumPolicy,ha,hb] at hr hs; exact hr.trans hs.symm
  · simp [SumPolicy,ha,hb] at hr hs; exact hr.trans hs.symm
  · simp [SumPolicy,ha,hb] at hr hs; exact hr.trans hs.symm
  · simp only [SumPolicy,ha,hb,ite_false] at hr hs
    exact aligned_functional a b _ _ _ r s hr hs

theorem pair_functional (model : BinaryParts → BinaryParts → Option U64 → Prop)
    (hm : ∀ x y, Functional (model x y)) (a b : U64) : Functional (PairPolicy model a b) := by
  intro r s hr hs
  rcases hr with ⟨ha,hr⟩ | ⟨hb,hr⟩ | ⟨x,y,hx,hy,hr⟩
  · rcases hs with ⟨_,hs⟩ | ⟨_,hs⟩ | ⟨x,y,hx,_,_⟩
    · exact hr.trans hs.symm
    · exact hr.trans hs.symm
    · have h := parts_functional a.val none (some x) ha hx; contradiction
  · rcases hs with ⟨_,hs⟩ | ⟨_,hs⟩ | ⟨x,y,_,hy,_⟩
    · exact hr.trans hs.symm
    · exact hr.trans hs.symm
    · have h := parts_functional b.val none (some y) hb hy; contradiction
  · rcases hs with ⟨ha,_⟩ | ⟨hb,_⟩ | ⟨x',y',hx',hy',hs⟩
    · have h := parts_functional a.val none (some x) ha hx; contradiction
    · have h := parts_functional b.val none (some y) hb hy; contradiction
    · have hx'' := Option.some.inj (parts_functional a.val (some x) (some x') hx hx')
      have hy'' := Option.some.inj (parts_functional b.val (some y) (some y') hy hy')
      subst x'; subst y'
      exact hm x y r s hr hs

theorem mul_functional (a b : U64) : Functional (MulPolicy a b) :=
  pair_functional _ (fun _ _ => ratio_functional _ _ _ _ _) a b

theorem div_functional (a b : U64) : Functional (DivPolicy a b) :=
  pair_functional _ (fun _ _ => ratio_functional _ _ _ _ _) a b

theorem add_functional (a b : U64) : Functional (AddPolicy a b) := by
  apply pair_functional
  intro x y r s hr hs
  obtain ⟨o,ho,hr⟩ := hr
  obtain ⟨o',ho',hs⟩ := hs
  have he := sum_functional x y o o' ho ho'
  subst o'
  cases o with
  | none => exact hr.trans hs.symm
  | some z => exact ratio_functional _ _ _ _ _ r s hr hs

theorem sub_functional (a b : U64) : Functional (SubPolicy a b) := by
  intro r s hr hs
  obtain ⟨nb,hb,hr⟩ := hr
  obtain ⟨nb',hb',hs⟩ := hs
  have he : nb = nb' := UScalar.eq_of_val_eq (hb.trans hb'.symm)
  subst nb'
  exact add_functional a nb r s hr hs

theorem rbind_functional {α β : Type} {p : Option α → Prop} {q : α → Option β → Prop}
    (hp : Functional p) (hq : ∀ x, Functional (q x)) : Functional (RBind p q) := by
  intro r s hr hs
  obtain ⟨o,ho,hr⟩ := hr
  obtain ⟨o',ho',hs⟩ := hs
  have he := hp o o' ho ho'
  subst o'
  cases o with
  | none => exact hr.trans hs.symm
  | some x => exact hq x r s hr hs

theorem negbind_functional {β : Type} (w : U64) {q : U64 → Option β → Prop}
    (hq : ∀ x, Functional (q x)) : Functional (NegBind w q) := by
  intro r s hr hs
  obtain ⟨nw,hw,hr⟩ := hr
  obtain ⟨nw',hw',hs⟩ := hs
  have he : nw = nw' := UScalar.eq_of_val_eq (hw.trans hw'.symm)
  subst nw'
  exact hq nw r s hr hs

theorem return_functional {α : Type} (v : α) : Functional (Return v) := by
  intro r s hr hs
  exact hr.trans hs.symm

theorem square_jet_functional (a da : U64) : Functional (SquarePolicy a da) := by
  unfold SquarePolicy
  apply rbind_functional (mul_functional a a)
  intro v
  apply rbind_functional (mul_functional TWO a)
  intro g
  apply rbind_functional (mul_functional g da)
  intro t
  apply rbind_functional (mul_functional TWO da)
  intro h
  exact return_functional _

theorem add_jet_functional (a b da db : U64) : Functional (AddJetPolicy a b da db) := by
  unfold AddJetPolicy
  apply rbind_functional (add_functional a b)
  intro v
  apply rbind_functional (add_functional da db)
  intro t
  exact return_functional _

theorem sub_jet_functional (a b da db : U64) : Functional (SubJetPolicy a b da db) := by
  unfold SubJetPolicy
  apply rbind_functional (sub_functional a b)
  intro v
  apply rbind_functional (sub_functional da db)
  intro t
  exact return_functional _

theorem mul_jet_functional (a b da db : U64) : Functional (MulJetPolicy a b da db) := by
  unfold MulJetPolicy
  apply rbind_functional (mul_functional a b)
  intro v
  apply rbind_functional (mul_functional da b)
  intro u
  apply rbind_functional (mul_functional a db)
  intro w
  apply rbind_functional (add_functional u w)
  intro t
  exact return_functional _

theorem reciprocal_jet_functional (a da : U64) : Functional (ReciprocalJetPolicy a da) := by
  unfold ReciprocalJetPolicy
  apply rbind_functional (div_functional ONE a)
  intro v
  apply rbind_functional (mul_functional v v)
  intro sq
  apply negbind_functional
  intro g
  apply rbind_functional (mul_functional g da)
  intro t
  apply rbind_functional (mul_functional TWO sq)
  intro tw
  apply rbind_functional (mul_functional tw v)
  intro c
  apply rbind_functional (mul_functional c da)
  intro h
  exact return_functional _

theorem div_jet_functional (a b da db : U64) : Functional (DivJetPolicy a b da db) := by
  unfold DivJetPolicy
  apply rbind_functional (div_functional a b)
  intro v
  apply rbind_functional (div_functional ONE b)
  intro iv
  apply rbind_functional (mul_functional v iv)
  intro gb0
  apply negbind_functional
  intro gb
  apply rbind_functional (mul_functional iv iv)
  intro cr0
  apply negbind_functional
  intro cr
  apply rbind_functional (mul_functional iv da)
  intro u
  apply rbind_functional (mul_functional gb db)
  intro w
  apply rbind_functional (add_functional u w)
  intro t
  apply rbind_functional (mul_functional cr db)
  intro ha
  apply rbind_functional (mul_functional TWO v)
  intro tw
  apply rbind_functional (mul_functional tw iv)
  intro tmp
  apply rbind_functional (mul_functional tmp iv)
  intro c
  apply rbind_functional (mul_functional cr da)
  intro h
  apply rbind_functional (mul_functional c db)
  intro k
  apply rbind_functional (add_functional h k)
  intro hb
  exact return_functional _

/-- A total computation with a functional relational specification returns
    exactly the unique specified value, and no effect or divergence. -/
theorem result_policy_iff {α : Type} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) (hf : Functional p) (r : α) : m = ok r ↔ p r := by
  constructor
  · intro hm
    rw [hm] at h
    exact (WP.spec_ok r).mp h
  · intro hp
    cases m using Result.cases with
    | ret v => exact congrArg ok (hf v r ((WP.spec_ok v).mp h) hp)
    | vis e k => exact False.elim ((WP.spec_vis e k).mp h)
    | div => exact False.elim (WP.spec_div.mp h)

/-- The policy determines one outcome for every machine-word request. -/
theorem policy_exists_unique {α : Type} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) (hf : Functional p) : ∃! r, p r := by
  obtain ⟨r, hr⟩ := WP.spec_exists h
  exact ⟨r, hr, fun s hs => hf s r hs hr⟩

/-- Rejection is equivalent to the absence of a policy-admitted result.
    In particular an implementation that always rejects cannot satisfy
    this theorem for a policy with successful witnesses. -/
theorem rejection_iff {α : Type} {m : Result (Option α)} {p : Option α → Prop}
    (h : WP.spec m p) (hf : Functional p) :
    m = ok none ↔ ¬ ∃ j, p (some j) := by
  rw [result_policy_iff h hf none]
  constructor
  · intro hn he
    obtain ⟨j, hj⟩ := he
    have hc := hf none (some j) hn hj
    contradiction
  · intro hn
    obtain ⟨r, hr⟩ := WP.spec_exists h
    cases r with
    | none => exact hr
    | some j => exact False.elim (hn ⟨j, hr⟩)

/-- Complete refinement of the *bounded exact-only* policy, not of general
    rounded arithmetic or a policy admitting every finite input. The
    relation is independent of the extracted program; success, rejection,
    totality, uniqueness and the numerical postcondition are all included. -/
def CompletePolicyRefinement {α : Type} (m : Result (Option α))
    (p q : Option α → Prop) : Prop :=
  (∃! r, p r) ∧ (∀ r, m = ok r ↔ p r) ∧
  (m = ok none ↔ ¬ ∃ j, p (some j)) ∧ (∀ r, p r → q r)

theorem complete_policy_refinement {α : Type} {m : Result (Option α)}
    {p q : Option α → Prop} (h : WP.spec m (fun r => p r ∧ q r))
    (hf : Functional p) : CompletePolicyRefinement m p q := by
  have hp : WP.spec m p := WP.spec_mono h (fun _ hr => hr.1)
  refine ⟨policy_exists_unique hp hf, result_policy_iff hp hf, rejection_iff hp hf, ?_⟩
  intro r hr
  have he := (result_policy_iff hp hf r).mpr hr
  rw [he] at h
  exact ((WP.spec_ok r).mp h).2

theorem add_primitive_complete (a b : U64) :
    CompletePolicyRefinement (exact_add_words a b) (AddPolicy a b)
      (PrimitivePost everywhere (·+·) a b) :=
  complete_policy_refinement (WP.spec_and (exact_add_policy a b) (exact_add_spec a b))
    (add_functional a b)

theorem sub_primitive_complete (a b : U64) :
    CompletePolicyRefinement (exact_sub_words a b) (SubPolicy a b)
      (PrimitivePost everywhere (·-·) a b) :=
  complete_policy_refinement (WP.spec_and (exact_sub_policy a b) (exact_sub_spec a b))
    (sub_functional a b)

theorem mul_primitive_complete (a b : U64) :
    CompletePolicyRefinement (exact_mul_words a b) (MulPolicy a b)
      (PrimitivePost everywhere (·*·) a b) :=
  complete_policy_refinement (WP.spec_and (exact_mul_policy a b) (exact_mul_spec a b))
    (mul_functional a b)

theorem div_primitive_complete (a b : U64) :
    CompletePolicyRefinement (exact_div_words a b) (DivPolicy a b)
      (PrimitivePost (fun _ y => y ≠ 0) (·/·) a b) :=
  complete_policy_refinement (WP.spec_and (exact_div_policy a b) (exact_div_spec a b))
    (div_functional a b)

theorem add_complete_refinement (a b da db : U64) :
    CompletePolicyRefinement (exact_add_jet a b da db) (AddJetPolicy a b da db)
      (BinaryRealPost everywhere addModel (·+·) (fun _ _ => 1) (fun _ _ => 1) a b da db) :=
  complete_policy_refinement (add_full_refinement a b da db) (add_jet_functional a b da db)

theorem sub_complete_refinement (a b da db : U64) :
    CompletePolicyRefinement (exact_sub_jet a b da db) (SubJetPolicy a b da db)
      (BinaryRealPost everywhere subModel (·-·) (fun _ _ => 1) (fun _ _ => -1) a b da db) :=
  complete_policy_refinement (sub_full_refinement a b da db) (sub_jet_functional a b da db)

theorem mul_complete_refinement (a b da db : U64) :
    CompletePolicyRefinement (exact_mul_jet a b da db) (MulJetPolicy a b da db)
      (BinaryRealPost everywhere mulModel (·*·) (fun _ y => y) (fun x _ => x) a b da db) :=
  complete_policy_refinement (mul_full_refinement a b da db) (mul_jet_functional a b da db)

theorem square_complete_refinement (a da : U64) :
    CompletePolicyRefinement (exact_square_jet a da) (SquarePolicy a da)
      (UnaryRealPost (fun _ => True) squareModel (fun a => a*a) (fun a => 2*a) a da) :=
  complete_policy_refinement (square_full_refinement a da) (square_jet_functional a da)

theorem reciprocal_complete_refinement (a da : U64) :
    CompletePolicyRefinement (exact_reciprocal_jet a da) (ReciprocalJetPolicy a da)
      (UnaryRealPost (fun x => x ≠ 0) reciprocalModel (fun a => 1/a) (fun a => -1/a^2) a da) :=
  complete_policy_refinement (reciprocal_full_refinement a da) (reciprocal_jet_functional a da)

theorem div_complete_refinement (a b da db : U64) :
    CompletePolicyRefinement (exact_div_jet a b da db) (DivJetPolicy a b da db)
      (BinaryRealPost (fun _ y => y ≠ 0) divModel (·/·) (fun _ y => 1/y) (fun x y => -x/y^2) a b da db) :=
  complete_policy_refinement (div_full_refinement a b da db) (div_jet_functional a b da db)

end AxiomADResearch.NativeExactArithmeticPolicyUnique
