import NativeExactArithmeticCalculus

namespace AxiomADResearch.NativeExactArithmeticAdmission
open Aeneas Aeneas.Std Result native_guards exact_arithmetic NativeExactArithmeticProof
open NativeExactArithmeticCalculus NativeBinary64Cells NativeBinary64Scale NativeBinary64Arithmetic
open NativeBinary64Rounding NativeNegateWord
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

/-- Independent finite-word admission policy. The ratio postcondition covers
    both branches: None means no matching finite magnitude exists, unless
    the ratio parameters themselves are invalid. -/
def RatioPolicy (n p d shift : Nat) (negative : Bool) (r : Option U64) : Prop :=
  if validRatio d shift then RatioPost n p d shift negative r else r = none

def PairPolicy (model : BinaryParts → BinaryParts → Option U64 → Prop)
    (a b : U64) (r : Option U64) : Prop :=
  (partsPost a.val none ∧ r = none) ∨ (partsPost b.val none ∧ r = none) ∨
  ∃ x y, partsPost a.val (some x) ∧ partsPost b.val (some y) ∧ model x y r

def MulPolicy := PairPolicy (fun x y => RatioPolicy
  (x.coefficient.val*y.coefficient.val) (x.power.val+y.power.val) 1 1074 (x.negative != y.negative))

def DivPolicy := PairPolicy (fun x y => RatioPolicy
  x.coefficient.val (x.power.val+1074) y.coefficient.val y.power.val (x.negative != y.negative))

theorem exact_mul_policy (a b : U64) : exact_mul_words a b ⦃ r => MulPolicy a b r ⦄ := by
  unfold exact_mul_words
  apply WP.spec_bind (binary_parts_spec a)
  intro ox hx
  cases ox with
  | none => exact (WP.spec_ok _).mpr (Or.inl ⟨hx,rfl⟩)
  | some x =>
    dsimp only
    apply WP.spec_bind (binary_parts_spec b)
    intro oy hy
    cases oy with
    | none => exact (WP.spec_ok _).mpr (Or.inr (Or.inl ⟨hy,rfl⟩))
    | some y =>
      dsimp only
      have hxv := partsPost_valid _ _ hx
      have hyv := partsPost_valid _ _ hy
      have hp : x.coefficient.val * y.coefficient.val ≤ U128.max := by
        rw [U128.max_eq]
        have h := Nat.mul_le_mul hxv.1 hyv.1
        unfold mantissaMax at h
        omega
      apply WP.spec_bind (U128.mul_spec (x:=x.coefficient) (y:=y.coefficient) hp)
      intro c hc
      apply WP.spec_bind (U32.add_spec (x:=x.power) (y:=y.power) (by have := hxv.2.1; have := hyv.2.1; scalar_tac))
      intro p hp'
      apply WP.spec_mono (exact_ratio_word_spec c p 1#u128 1074#u32 (x.negative != y.negative))
      intro r hr
      right; right
      refine ⟨x,y,hx,hy,?_⟩
      simpa [RatioPolicy,hc,hp'] using hr

theorem exact_div_policy (a b : U64) : exact_div_words a b ⦃ r => DivPolicy a b r ⦄ := by
  unfold exact_div_words
  apply WP.spec_bind (binary_parts_spec a)
  intro ox hx
  cases ox with
  | none => exact (WP.spec_ok _).mpr (Or.inl ⟨hx,rfl⟩)
  | some x =>
    dsimp only
    apply WP.spec_bind (binary_parts_spec b)
    intro oy hy
    cases oy with
    | none => exact (WP.spec_ok _).mpr (Or.inr (Or.inl ⟨hy,rfl⟩))
    | some y =>
      dsimp only
      have hxv := partsPost_valid _ _ hx
      apply WP.spec_bind (U32.add_spec (x:=x.power) (y:=1074#u32) (by have := hxv.2.1; scalar_tac))
      intro p hp
      apply WP.spec_mono (exact_ratio_word_spec x.coefficient p y.coefficient y.power (x.negative != y.negative))
      intro r hr
      right; right
      refine ⟨x,y,hx,hy,?_⟩
      simpa [RatioPolicy,hp] using hr

/-- Exact alignment policy, independent of the executable shifting loop.
    A failure is possible only when either aligned coefficient cannot fit,
    or the exact same-sign sum overflows the coefficient carrier. -/
def AlignedPolicy (a b : BinaryParts) (ac bc p : Nat) (r : Option BinaryParts) : Prop :=
  if U128.max < ac ∨ U128.max < bc then r = none else
  match r with
  | none => coefficientPost ac bc a.negative b.negative none
  | some z => z.power.val = p ∧ coefficientPost ac bc a.negative b.negative (some (z.negative,z.coefficient))

def SumPolicy (a b : BinaryParts) (r : Option BinaryParts) : Prop :=
  if a.coefficient.val = 0 then
    if b.coefficient.val = 0 then r = some ⟨a.negative && b.negative,0#u128,0#u32⟩
    else r = some b
  else if b.coefficient.val = 0 then r = some a
  else
    let p := min a.power.val b.power.val
    AlignedPolicy a b (a.coefficient.val*2^(a.power.val-p)) (b.coefficient.val*2^(b.power.val-p)) p r

theorem aligned_policy_spec (a b : BinaryParts) (ac bc : U128) (p : U32) :
    (do let o ← combine_coefficients ac a.negative bc b.negative
        match o with
        | none => ok none
        | some pair =>
          let (s,c) := pair
          ok (some (⟨s,c,p⟩ : BinaryParts)))
      ⦃ r => AlignedPolicy a b ac.val bc.val p.val r ⦄ := by
  apply WP.spec_bind (combine_coefficients_spec ac bc a.negative b.negative)
  intro o ho
  have ha : ac.val ≤ U128.max := by rw [U128.max_eq]; exact U128.le_max ac
  have hb : bc.val ≤ U128.max := by rw [U128.max_eq]; exact U128.le_max bc
  have hn : ¬ (U128.max < ac.val ∨ U128.max < bc.val) := by omega
  cases o with
  | none =>
    apply (WP.spec_ok _).mpr
    simp only [AlignedPolicy,hn,ite_false]
    exact ho
  | some v =>
    obtain ⟨s,c⟩ := v
    apply (WP.spec_ok _).mpr
    simp only [AlignedPolicy,hn,ite_false]
    exact ⟨trivial,ho⟩

theorem sum_policy_spec (a b : BinaryParts) : sum_binary_parts a b ⦃ r => SumPolicy a b r ⦄ := by
  unfold sum_binary_parts
  split
  next haz =>
    have ha : a.coefficient.val = 0 := by simpa using congrArg (fun x : U128 => x.val) haz
    split
    next hbz =>
      have hb : b.coefficient.val = 0 := by simpa using congrArg (fun x : U128 => x.val) hbz
      cases h : a.negative <;> simp [h,WP.spec_ok,SumPolicy,ha,hb]
    next hbz =>
      have hb : b.coefficient.val ≠ 0 := by intro hh; apply hbz; apply UScalar.eq_of_val_eq; simpa using hh
      simp [WP.spec_ok,SumPolicy,ha,hb]
  next haz =>
    have ha : a.coefficient.val ≠ 0 := by intro hh; apply haz; apply UScalar.eq_of_val_eq; simpa using hh
    split
    next hbz =>
      have hb : b.coefficient.val = 0 := by simpa using congrArg (fun x : U128 => x.val) hbz
      simp [WP.spec_ok,SumPolicy,ha,hb]
    next hbz =>
      have hb : b.coefficient.val ≠ 0 := by intro hh; apply hbz; apply UScalar.eq_of_val_eq; simpa using hh
      split
      next h =>
        have hle : b.power.val ≤ a.power.val := h
        simp only [SumPolicy,ha,hb,ite_false,Nat.min_eq_right hle,Nat.sub_self,pow_zero,Nat.mul_one]
        apply WP.spec_bind (U32.sub_spec hle)
        intro d hd
        apply WP.spec_bind (exact_scale_spec a.coefficient d)
        intro o ho
        cases o with
        | none => simp [WP.spec_ok,AlignedPolicy,scalePost,hd.1] at ho ⊢; simp [ho]
        | some v =>
          simp only [scalePost,hd.1] at ho
          dsimp only
          rw [←ho]
          exact aligned_policy_spec a b v b.coefficient b.power
      next h =>
        have hle : a.power.val ≤ b.power.val := by have hh : ¬ b.power.val ≤ a.power.val := h; omega
        simp only [SumPolicy,ha,hb,ite_false,Nat.min_eq_left hle,Nat.sub_self,pow_zero,Nat.mul_one]
        apply WP.spec_bind (U32.sub_spec hle)
        intro d hd
        apply WP.spec_bind (exact_scale_spec b.coefficient d)
        intro o ho
        cases o with
        | none => simp [WP.spec_ok,AlignedPolicy,scalePost,hd.1] at ho ⊢; simp [ho]
        | some v =>
          simp only [scalePost,hd.1] at ho
          dsimp only
          rw [←ho]
          exact aligned_policy_spec a b a.coefficient v a.power

def AddPolicy := PairPolicy (fun x y r =>
  ∃ o, SumPolicy x y o ∧ match o with
  | none => r = none
  | some z => RatioPolicy z.coefficient.val z.power.val 1 0 z.negative r)

theorem exact_add_policy (a b : U64) : exact_add_words a b ⦃ r => AddPolicy a b r ⦄ := by
  unfold exact_add_words
  apply WP.spec_bind (binary_parts_spec a)
  intro ox hx
  cases ox with
  | none => exact (WP.spec_ok _).mpr (Or.inl ⟨hx,rfl⟩)
  | some x =>
    dsimp only
    apply WP.spec_bind (binary_parts_spec b)
    intro oy hy
    cases oy with
    | none => exact (WP.spec_ok _).mpr (Or.inr (Or.inl ⟨hy,rfl⟩))
    | some y =>
      dsimp only
      apply WP.spec_bind (sum_policy_spec x y)
      intro o ho
      cases o with
      | none => exact (WP.spec_ok _).mpr (Or.inr (Or.inr ⟨x,y,hx,hy,none,ho,rfl⟩))
      | some z =>
        dsimp only
        apply WP.spec_mono (exact_ratio_word_spec z.coefficient z.power 1#u128 0#u32 z.negative)
        intro r hr
        right; right
        refine ⟨x,y,hx,hy,some z,ho,?_⟩
        simpa [RatioPolicy] using hr

def SubPolicy (a b : U64) (r : Option U64) : Prop :=
  ∃ nb : U64, nb.val = flipped b.val ∧ AddPolicy a nb r

theorem exact_sub_policy (a b : U64) : exact_sub_words a b ⦃ r => SubPolicy a b r ⦄ := by
  unfold exact_sub_words
  apply WP.spec_bind (negate_word_spec b)
  intro nb hnb
  apply WP.spec_mono (exact_add_policy a nb)
  intro r hr
  exact ⟨nb,hnb,hr⟩

/-- The first failed mathematical intermediate forces rejection. -/
def RBind {α β : Type} (p : Option α → Prop) (q : α → Option β → Prop) (r : Option β) : Prop :=
  ∃ o, p o ∧ match o with | none => r = none | some v => q v r

def Return {α : Type} (v : α) (r : Option α) : Prop := r = some v

theorem option_spec_bind {α β : Type} {f : Result (Option α)} {p : Option α → Prop}
    {g : α → Result (Option β)} {q : α → Option β → Prop}
    (hf : f ⦃ r => p r ⦄) (hg : ∀ a, g a ⦃ r => q a r ⦄) :
    (do let o ← f; match o with | none => ok none | some v => g v) ⦃ r => RBind p q r ⦄ := by
  apply WP.spec_bind hf
  intro o ho
  cases o with
  | none => exact (WP.spec_ok _).mpr ⟨none,ho,rfl⟩
  | some v =>
    apply WP.spec_mono (hg v)
    intro r hr
    exact ⟨some v,ho,hr⟩

/-- Reference admission for the independent square formulas, including the
    exact intermediate products required by this API. -/
def SquarePolicy (a da : U64) : Option UnaryJet → Prop :=
  RBind (MulPolicy a a) fun v =>
  RBind (MulPolicy TWO a) fun g =>
  RBind (MulPolicy g da) fun t =>
  RBind (MulPolicy TWO da) fun h => Return ⟨v,t,g,h⟩

theorem square_policy_spec (a da : U64) : exact_square_jet a da ⦃ r => SquarePolicy a da r ⦄ := by
  unfold exact_square_jet SquarePolicy
  apply WP.spec_bind (exact_mul_policy a a)
  intro o_v h_v
  cases o_v with
  | none => exact (WP.spec_ok _).mpr ⟨none,h_v,rfl⟩
  | some v =>
    refine WP.spec_mono (P₀:=(RBind (MulPolicy TWO a) fun g => RBind (MulPolicy g da) fun t => RBind (MulPolicy TWO da) fun h => Return ⟨v,t,g,h⟩)) ?_ ?_
    · apply WP.spec_bind (exact_mul_policy TWO a)
      intro o_g h_g
      cases o_g with
      | none => exact (WP.spec_ok _).mpr ⟨none,h_g,rfl⟩
      | some g =>
        refine WP.spec_mono (P₀:=(RBind (MulPolicy g da) fun t => RBind (MulPolicy TWO da) fun h => Return ⟨v,t,g,h⟩)) ?_ ?_
        · apply WP.spec_bind (exact_mul_policy g da)
          intro o_t h_t
          cases o_t with
          | none => exact (WP.spec_ok _).mpr ⟨none,h_t,rfl⟩
          | some t =>
            refine WP.spec_mono (P₀:=(RBind (MulPolicy TWO da) fun h => Return ⟨v,t,g,h⟩)) ?_ ?_
            · apply WP.spec_bind (exact_mul_policy TWO da)
              intro o_h h_h
              cases o_h with
              | none => exact (WP.spec_ok _).mpr ⟨none,h_h,rfl⟩
              | some h =>
                refine WP.spec_mono (P₀:=( Return ⟨v,t,g,h⟩)) ?_ ?_
                · exact (WP.spec_ok _).mpr rfl
                · intro r hr
                  exact ⟨some h,h_h,hr⟩
            · intro r hr
              exact ⟨some t,h_t,hr⟩
        · intro r hr
          exact ⟨some g,h_g,hr⟩
    · intro r hr
      exact ⟨some v,h_v,hr⟩

/-- Both admission/rejection and accepted calculus semantics in one theorem. -/
theorem square_full_refinement (a da : U64) : exact_square_jet a da ⦃ r =>
    SquarePolicy a da r ∧
    UnaryRealPost (fun _ => True) squareModel (fun a => a*a) (fun a => 2*a) a da r ⦄ :=
  WP.spec_and (square_policy_spec a da) (exact_square_refinement a da)


/-- Pure sign-word transformation in the independent policy. -/
def NegBind {β : Type} (w : U64) (q : U64 → Option β → Prop) (r : Option β) : Prop :=
  ∃ nw : U64, nw.val = flipped w.val ∧ q nw r

theorem negate_spec_bind {β : Type} (w : U64) {g : U64 → Result (Option β)}
    {q : U64 → Option β → Prop} (hg : ∀ a, g a ⦃ r => q a r ⦄) :
    (do let nw ← negate_word w; g nw) ⦃ r => NegBind w q r ⦄ := by
  apply WP.spec_bind (negate_word_spec w)
  intro nw h
  apply WP.spec_mono (hg nw)
  intro r hr
  exact ⟨nw,h,hr⟩

def AddJetPolicy (a b da db : U64) : Option BinaryJet → Prop :=
  RBind (AddPolicy a b) fun v =>
  RBind (AddPolicy da db) fun t =>
  Return ⟨v,t,ONE,ONE,0#u64,0#u64⟩

theorem add_policy_spec (a b da db : U64) : exact_add_jet a b da db ⦃ r => AddJetPolicy a b da db r ⦄ := by
  unfold exact_add_jet AddJetPolicy
  apply WP.spec_bind (exact_add_policy a b)
  intro o_v h_v
  cases o_v with
  | none => exact (WP.spec_ok _).mpr ⟨none,h_v,rfl⟩
  | some v =>
    refine WP.spec_mono (P₀:=(RBind (AddPolicy da db) fun t => Return ⟨v,t,ONE,ONE,0#u64,0#u64⟩)) ?_ ?_
    · apply WP.spec_bind (exact_add_policy da db)
      intro o_t h_t
      cases o_t with
      | none => exact (WP.spec_ok _).mpr ⟨none,h_t,rfl⟩
      | some t =>
        refine WP.spec_mono (P₀:=( Return ⟨v,t,ONE,ONE,0#u64,0#u64⟩)) ?_ ?_
        · exact (WP.spec_ok _).mpr rfl
        · intro r hr
          exact ⟨some t,h_t,hr⟩
    · intro r hr
      exact ⟨some v,h_v,hr⟩

theorem add_full_refinement (a b da db : U64) : exact_add_jet a b da db ⦃ r =>
    AddJetPolicy a b da db r ∧
    BinaryRealPost everywhere addModel (·+·) (fun _ _ => 1) (fun _ _ => 1) a b da db r ⦄ :=
  WP.spec_and (add_policy_spec a b da db) (exact_add_refinement a b da db)

def SubJetPolicy (a b da db : U64) : Option BinaryJet → Prop :=
  RBind (SubPolicy a b) fun v =>
  RBind (SubPolicy da db) fun t =>
  Return ⟨v,t,ONE,MINUS_ONE,0#u64,0#u64⟩

theorem sub_policy_spec (a b da db : U64) : exact_sub_jet a b da db ⦃ r => SubJetPolicy a b da db r ⦄ := by
  unfold exact_sub_jet SubJetPolicy
  apply WP.spec_bind (exact_sub_policy a b)
  intro o_v h_v
  cases o_v with
  | none => exact (WP.spec_ok _).mpr ⟨none,h_v,rfl⟩
  | some v =>
    refine WP.spec_mono (P₀:=(RBind (SubPolicy da db) fun t => Return ⟨v,t,ONE,MINUS_ONE,0#u64,0#u64⟩)) ?_ ?_
    · apply WP.spec_bind (exact_sub_policy da db)
      intro o_t h_t
      cases o_t with
      | none => exact (WP.spec_ok _).mpr ⟨none,h_t,rfl⟩
      | some t =>
        refine WP.spec_mono (P₀:=( Return ⟨v,t,ONE,MINUS_ONE,0#u64,0#u64⟩)) ?_ ?_
        · exact (WP.spec_ok _).mpr rfl
        · intro r hr
          exact ⟨some t,h_t,hr⟩
    · intro r hr
      exact ⟨some v,h_v,hr⟩

theorem sub_full_refinement (a b da db : U64) : exact_sub_jet a b da db ⦃ r =>
    SubJetPolicy a b da db r ∧
    BinaryRealPost everywhere subModel (·-·) (fun _ _ => 1) (fun _ _ => -1) a b da db r ⦄ :=
  WP.spec_and (sub_policy_spec a b da db) (exact_sub_refinement a b da db)

def MulJetPolicy (a b da db : U64) : Option BinaryJet → Prop :=
  RBind (MulPolicy a b) fun v =>
  RBind (MulPolicy da b) fun u =>
  RBind (MulPolicy a db) fun w =>
  RBind (AddPolicy u w) fun t =>
  Return ⟨v,t,b,a,db,da⟩

theorem mul_policy_spec (a b da db : U64) : exact_mul_jet a b da db ⦃ r => MulJetPolicy a b da db r ⦄ := by
  unfold exact_mul_jet MulJetPolicy
  apply WP.spec_bind (exact_mul_policy a b)
  intro o_v h_v
  cases o_v with
  | none => exact (WP.spec_ok _).mpr ⟨none,h_v,rfl⟩
  | some v =>
    refine WP.spec_mono (P₀:=(RBind (MulPolicy da b) fun u => RBind (MulPolicy a db) fun w => RBind (AddPolicy u w) fun t => Return ⟨v,t,b,a,db,da⟩)) ?_ ?_
    · apply WP.spec_bind (exact_mul_policy da b)
      intro o_u h_u
      cases o_u with
      | none => exact (WP.spec_ok _).mpr ⟨none,h_u,rfl⟩
      | some u =>
        refine WP.spec_mono (P₀:=(RBind (MulPolicy a db) fun w => RBind (AddPolicy u w) fun t => Return ⟨v,t,b,a,db,da⟩)) ?_ ?_
        · apply WP.spec_bind (exact_mul_policy a db)
          intro o_w h_w
          cases o_w with
          | none => exact (WP.spec_ok _).mpr ⟨none,h_w,rfl⟩
          | some w =>
            refine WP.spec_mono (P₀:=(RBind (AddPolicy u w) fun t => Return ⟨v,t,b,a,db,da⟩)) ?_ ?_
            · apply WP.spec_bind (exact_add_policy u w)
              intro o_t h_t
              cases o_t with
              | none => exact (WP.spec_ok _).mpr ⟨none,h_t,rfl⟩
              | some t =>
                refine WP.spec_mono (P₀:=( Return ⟨v,t,b,a,db,da⟩)) ?_ ?_
                · exact (WP.spec_ok _).mpr rfl
                · intro r hr
                  exact ⟨some t,h_t,hr⟩
            · intro r hr
              exact ⟨some w,h_w,hr⟩
        · intro r hr
          exact ⟨some u,h_u,hr⟩
    · intro r hr
      exact ⟨some v,h_v,hr⟩

theorem mul_full_refinement (a b da db : U64) : exact_mul_jet a b da db ⦃ r =>
    MulJetPolicy a b da db r ∧
    BinaryRealPost everywhere mulModel (·*·) (fun _ y => y) (fun x _ => x) a b da db r ⦄ :=
  WP.spec_and (mul_policy_spec a b da db) (exact_mul_refinement a b da db)

def ReciprocalJetPolicy (a da : U64) : Option UnaryJet → Prop :=
  RBind (DivPolicy ONE a) fun v =>
  RBind (MulPolicy v v) fun sq =>
  NegBind sq fun g =>
  RBind (MulPolicy g da) fun t =>
  RBind (MulPolicy TWO sq) fun tw =>
  RBind (MulPolicy tw v) fun c =>
  RBind (MulPolicy c da) fun h =>
  Return ⟨v,t,g,h⟩

theorem reciprocal_policy_spec (a da : U64) : exact_reciprocal_jet a da ⦃ r => ReciprocalJetPolicy a da r ⦄ := by
  unfold exact_reciprocal_jet ReciprocalJetPolicy
  apply WP.spec_bind (exact_div_policy ONE a)
  intro o_v h_v
  cases o_v with
  | none => exact (WP.spec_ok _).mpr ⟨none,h_v,rfl⟩
  | some v =>
    refine WP.spec_mono (P₀:=(RBind (MulPolicy v v) fun sq => NegBind sq fun g => RBind (MulPolicy g da) fun t => RBind (MulPolicy TWO sq) fun tw => RBind (MulPolicy tw v) fun c => RBind (MulPolicy c da) fun h => Return ⟨v,t,g,h⟩)) ?_ ?_
    · apply WP.spec_bind (exact_mul_policy v v)
      intro o_sq h_sq
      cases o_sq with
      | none => exact (WP.spec_ok _).mpr ⟨none,h_sq,rfl⟩
      | some sq =>
        refine WP.spec_mono (P₀:=(NegBind sq fun g => RBind (MulPolicy g da) fun t => RBind (MulPolicy TWO sq) fun tw => RBind (MulPolicy tw v) fun c => RBind (MulPolicy c da) fun h => Return ⟨v,t,g,h⟩)) ?_ ?_
        · apply WP.spec_bind (negate_word_spec sq)
          intro g h_g
          refine WP.spec_mono (P₀:=(RBind (MulPolicy g da) fun t => RBind (MulPolicy TWO sq) fun tw => RBind (MulPolicy tw v) fun c => RBind (MulPolicy c da) fun h => Return ⟨v,t,g,h⟩)) ?_ ?_
          · apply WP.spec_bind (exact_mul_policy g da)
            intro o_t h_t
            cases o_t with
            | none => exact (WP.spec_ok _).mpr ⟨none,h_t,rfl⟩
            | some t =>
              refine WP.spec_mono (P₀:=(RBind (MulPolicy TWO sq) fun tw => RBind (MulPolicy tw v) fun c => RBind (MulPolicy c da) fun h => Return ⟨v,t,g,h⟩)) ?_ ?_
              · apply WP.spec_bind (exact_mul_policy TWO sq)
                intro o_tw h_tw
                cases o_tw with
                | none => exact (WP.spec_ok _).mpr ⟨none,h_tw,rfl⟩
                | some tw =>
                  refine WP.spec_mono (P₀:=(RBind (MulPolicy tw v) fun c => RBind (MulPolicy c da) fun h => Return ⟨v,t,g,h⟩)) ?_ ?_
                  · apply WP.spec_bind (exact_mul_policy tw v)
                    intro o_c h_c
                    cases o_c with
                    | none => exact (WP.spec_ok _).mpr ⟨none,h_c,rfl⟩
                    | some c =>
                      refine WP.spec_mono (P₀:=(RBind (MulPolicy c da) fun h => Return ⟨v,t,g,h⟩)) ?_ ?_
                      · apply WP.spec_bind (exact_mul_policy c da)
                        intro o_h h_h
                        cases o_h with
                        | none => exact (WP.spec_ok _).mpr ⟨none,h_h,rfl⟩
                        | some h =>
                          refine WP.spec_mono (P₀:=( Return ⟨v,t,g,h⟩)) ?_ ?_
                          · exact (WP.spec_ok _).mpr rfl
                          · intro r hr
                            exact ⟨some h,h_h,hr⟩
                      · intro r hr
                        exact ⟨some c,h_c,hr⟩
                  · intro r hr
                    exact ⟨some tw,h_tw,hr⟩
              · intro r hr
                exact ⟨some t,h_t,hr⟩
          · intro r hr
            exact ⟨g,h_g,hr⟩
        · intro r hr
          exact ⟨some sq,h_sq,hr⟩
    · intro r hr
      exact ⟨some v,h_v,hr⟩

theorem reciprocal_full_refinement (a da : U64) : exact_reciprocal_jet a da ⦃ r =>
    ReciprocalJetPolicy a da r ∧
    UnaryRealPost (fun x => x ≠ 0) reciprocalModel (fun a => 1/a) (fun a => -1/a^2) a da r ⦄ :=
  WP.spec_and (reciprocal_policy_spec a da) (exact_reciprocal_refinement a da)

def DivJetPolicy (a b da db : U64) : Option BinaryJet → Prop :=
  RBind (DivPolicy a b) fun v =>
  RBind (DivPolicy ONE b) fun iv =>
  RBind (MulPolicy v iv) fun gb0 =>
  NegBind gb0 fun gb =>
  RBind (MulPolicy iv iv) fun cr0 =>
  NegBind cr0 fun cr =>
  RBind (MulPolicy iv da) fun u =>
  RBind (MulPolicy gb db) fun w =>
  RBind (AddPolicy u w) fun t =>
  RBind (MulPolicy cr db) fun ha =>
  RBind (MulPolicy TWO v) fun tw =>
  RBind (MulPolicy tw iv) fun tmp =>
  RBind (MulPolicy tmp iv) fun c =>
  RBind (MulPolicy cr da) fun h =>
  RBind (MulPolicy c db) fun k =>
  RBind (AddPolicy h k) fun hb =>
  Return ⟨v,t,iv,gb,ha,hb⟩

theorem div_policy_spec (a b da db : U64) : exact_div_jet a b da db ⦃ r => DivJetPolicy a b da db r ⦄ := by
  unfold exact_div_jet DivJetPolicy
  apply WP.spec_bind (exact_div_policy a b)
  intro o_v h_v
  cases o_v with
  | none => exact (WP.spec_ok _).mpr ⟨none,h_v,rfl⟩
  | some v =>
    refine WP.spec_mono (P₀:=(RBind (DivPolicy ONE b) fun iv => RBind (MulPolicy v iv) fun gb0 => NegBind gb0 fun gb => RBind (MulPolicy iv iv) fun cr0 => NegBind cr0 fun cr => RBind (MulPolicy iv da) fun u => RBind (MulPolicy gb db) fun w => RBind (AddPolicy u w) fun t => RBind (MulPolicy cr db) fun ha => RBind (MulPolicy TWO v) fun tw => RBind (MulPolicy tw iv) fun tmp => RBind (MulPolicy tmp iv) fun c => RBind (MulPolicy cr da) fun h => RBind (MulPolicy c db) fun k => RBind (AddPolicy h k) fun hb => Return ⟨v,t,iv,gb,ha,hb⟩)) ?_ ?_
    · apply WP.spec_bind (exact_div_policy ONE b)
      intro o_iv h_iv
      cases o_iv with
      | none => exact (WP.spec_ok _).mpr ⟨none,h_iv,rfl⟩
      | some iv =>
        refine WP.spec_mono (P₀:=(RBind (MulPolicy v iv) fun gb0 => NegBind gb0 fun gb => RBind (MulPolicy iv iv) fun cr0 => NegBind cr0 fun cr => RBind (MulPolicy iv da) fun u => RBind (MulPolicy gb db) fun w => RBind (AddPolicy u w) fun t => RBind (MulPolicy cr db) fun ha => RBind (MulPolicy TWO v) fun tw => RBind (MulPolicy tw iv) fun tmp => RBind (MulPolicy tmp iv) fun c => RBind (MulPolicy cr da) fun h => RBind (MulPolicy c db) fun k => RBind (AddPolicy h k) fun hb => Return ⟨v,t,iv,gb,ha,hb⟩)) ?_ ?_
        · apply WP.spec_bind (exact_mul_policy v iv)
          intro o_gb0 h_gb0
          cases o_gb0 with
          | none => exact (WP.spec_ok _).mpr ⟨none,h_gb0,rfl⟩
          | some gb0 =>
            refine WP.spec_mono (P₀:=(NegBind gb0 fun gb => RBind (MulPolicy iv iv) fun cr0 => NegBind cr0 fun cr => RBind (MulPolicy iv da) fun u => RBind (MulPolicy gb db) fun w => RBind (AddPolicy u w) fun t => RBind (MulPolicy cr db) fun ha => RBind (MulPolicy TWO v) fun tw => RBind (MulPolicy tw iv) fun tmp => RBind (MulPolicy tmp iv) fun c => RBind (MulPolicy cr da) fun h => RBind (MulPolicy c db) fun k => RBind (AddPolicy h k) fun hb => Return ⟨v,t,iv,gb,ha,hb⟩)) ?_ ?_
            · apply WP.spec_bind (negate_word_spec gb0)
              intro gb h_gb
              refine WP.spec_mono (P₀:=(RBind (MulPolicy iv iv) fun cr0 => NegBind cr0 fun cr => RBind (MulPolicy iv da) fun u => RBind (MulPolicy gb db) fun w => RBind (AddPolicy u w) fun t => RBind (MulPolicy cr db) fun ha => RBind (MulPolicy TWO v) fun tw => RBind (MulPolicy tw iv) fun tmp => RBind (MulPolicy tmp iv) fun c => RBind (MulPolicy cr da) fun h => RBind (MulPolicy c db) fun k => RBind (AddPolicy h k) fun hb => Return ⟨v,t,iv,gb,ha,hb⟩)) ?_ ?_
              · apply WP.spec_bind (exact_mul_policy iv iv)
                intro o_cr0 h_cr0
                cases o_cr0 with
                | none => exact (WP.spec_ok _).mpr ⟨none,h_cr0,rfl⟩
                | some cr0 =>
                  refine WP.spec_mono (P₀:=(NegBind cr0 fun cr => RBind (MulPolicy iv da) fun u => RBind (MulPolicy gb db) fun w => RBind (AddPolicy u w) fun t => RBind (MulPolicy cr db) fun ha => RBind (MulPolicy TWO v) fun tw => RBind (MulPolicy tw iv) fun tmp => RBind (MulPolicy tmp iv) fun c => RBind (MulPolicy cr da) fun h => RBind (MulPolicy c db) fun k => RBind (AddPolicy h k) fun hb => Return ⟨v,t,iv,gb,ha,hb⟩)) ?_ ?_
                  · apply WP.spec_bind (negate_word_spec cr0)
                    intro cr h_cr
                    refine WP.spec_mono (P₀:=(RBind (MulPolicy iv da) fun u => RBind (MulPolicy gb db) fun w => RBind (AddPolicy u w) fun t => RBind (MulPolicy cr db) fun ha => RBind (MulPolicy TWO v) fun tw => RBind (MulPolicy tw iv) fun tmp => RBind (MulPolicy tmp iv) fun c => RBind (MulPolicy cr da) fun h => RBind (MulPolicy c db) fun k => RBind (AddPolicy h k) fun hb => Return ⟨v,t,iv,gb,ha,hb⟩)) ?_ ?_
                    · apply WP.spec_bind (exact_mul_policy iv da)
                      intro o_u h_u
                      cases o_u with
                      | none => exact (WP.spec_ok _).mpr ⟨none,h_u,rfl⟩
                      | some u =>
                        refine WP.spec_mono (P₀:=(RBind (MulPolicy gb db) fun w => RBind (AddPolicy u w) fun t => RBind (MulPolicy cr db) fun ha => RBind (MulPolicy TWO v) fun tw => RBind (MulPolicy tw iv) fun tmp => RBind (MulPolicy tmp iv) fun c => RBind (MulPolicy cr da) fun h => RBind (MulPolicy c db) fun k => RBind (AddPolicy h k) fun hb => Return ⟨v,t,iv,gb,ha,hb⟩)) ?_ ?_
                        · apply WP.spec_bind (exact_mul_policy gb db)
                          intro o_w h_w
                          cases o_w with
                          | none => exact (WP.spec_ok _).mpr ⟨none,h_w,rfl⟩
                          | some w =>
                            refine WP.spec_mono (P₀:=(RBind (AddPolicy u w) fun t => RBind (MulPolicy cr db) fun ha => RBind (MulPolicy TWO v) fun tw => RBind (MulPolicy tw iv) fun tmp => RBind (MulPolicy tmp iv) fun c => RBind (MulPolicy cr da) fun h => RBind (MulPolicy c db) fun k => RBind (AddPolicy h k) fun hb => Return ⟨v,t,iv,gb,ha,hb⟩)) ?_ ?_
                            · apply WP.spec_bind (exact_add_policy u w)
                              intro o_t h_t
                              cases o_t with
                              | none => exact (WP.spec_ok _).mpr ⟨none,h_t,rfl⟩
                              | some t =>
                                refine WP.spec_mono (P₀:=(RBind (MulPolicy cr db) fun ha => RBind (MulPolicy TWO v) fun tw => RBind (MulPolicy tw iv) fun tmp => RBind (MulPolicy tmp iv) fun c => RBind (MulPolicy cr da) fun h => RBind (MulPolicy c db) fun k => RBind (AddPolicy h k) fun hb => Return ⟨v,t,iv,gb,ha,hb⟩)) ?_ ?_
                                · apply WP.spec_bind (exact_mul_policy cr db)
                                  intro o_ha h_ha
                                  cases o_ha with
                                  | none => exact (WP.spec_ok _).mpr ⟨none,h_ha,rfl⟩
                                  | some ha =>
                                    refine WP.spec_mono (P₀:=(RBind (MulPolicy TWO v) fun tw => RBind (MulPolicy tw iv) fun tmp => RBind (MulPolicy tmp iv) fun c => RBind (MulPolicy cr da) fun h => RBind (MulPolicy c db) fun k => RBind (AddPolicy h k) fun hb => Return ⟨v,t,iv,gb,ha,hb⟩)) ?_ ?_
                                    · apply WP.spec_bind (exact_mul_policy TWO v)
                                      intro o_tw h_tw
                                      cases o_tw with
                                      | none => exact (WP.spec_ok _).mpr ⟨none,h_tw,rfl⟩
                                      | some tw =>
                                        refine WP.spec_mono (P₀:=(RBind (MulPolicy tw iv) fun tmp => RBind (MulPolicy tmp iv) fun c => RBind (MulPolicy cr da) fun h => RBind (MulPolicy c db) fun k => RBind (AddPolicy h k) fun hb => Return ⟨v,t,iv,gb,ha,hb⟩)) ?_ ?_
                                        · apply WP.spec_bind (exact_mul_policy tw iv)
                                          intro o_tmp h_tmp
                                          cases o_tmp with
                                          | none => exact (WP.spec_ok _).mpr ⟨none,h_tmp,rfl⟩
                                          | some tmp =>
                                            refine WP.spec_mono (P₀:=(RBind (MulPolicy tmp iv) fun c => RBind (MulPolicy cr da) fun h => RBind (MulPolicy c db) fun k => RBind (AddPolicy h k) fun hb => Return ⟨v,t,iv,gb,ha,hb⟩)) ?_ ?_
                                            · apply WP.spec_bind (exact_mul_policy tmp iv)
                                              intro o_c h_c
                                              cases o_c with
                                              | none => exact (WP.spec_ok _).mpr ⟨none,h_c,rfl⟩
                                              | some c =>
                                                refine WP.spec_mono (P₀:=(RBind (MulPolicy cr da) fun h => RBind (MulPolicy c db) fun k => RBind (AddPolicy h k) fun hb => Return ⟨v,t,iv,gb,ha,hb⟩)) ?_ ?_
                                                · apply WP.spec_bind (exact_mul_policy cr da)
                                                  intro o_h h_h
                                                  cases o_h with
                                                  | none => exact (WP.spec_ok _).mpr ⟨none,h_h,rfl⟩
                                                  | some h =>
                                                    refine WP.spec_mono (P₀:=(RBind (MulPolicy c db) fun k => RBind (AddPolicy h k) fun hb => Return ⟨v,t,iv,gb,ha,hb⟩)) ?_ ?_
                                                    · apply WP.spec_bind (exact_mul_policy c db)
                                                      intro o_k h_k
                                                      cases o_k with
                                                      | none => exact (WP.spec_ok _).mpr ⟨none,h_k,rfl⟩
                                                      | some k =>
                                                        refine WP.spec_mono (P₀:=(RBind (AddPolicy h k) fun hb => Return ⟨v,t,iv,gb,ha,hb⟩)) ?_ ?_
                                                        · apply WP.spec_bind (exact_add_policy h k)
                                                          intro o_hb h_hb
                                                          cases o_hb with
                                                          | none => exact (WP.spec_ok _).mpr ⟨none,h_hb,rfl⟩
                                                          | some hb =>
                                                            refine WP.spec_mono (P₀:=( Return ⟨v,t,iv,gb,ha,hb⟩)) ?_ ?_
                                                            · exact (WP.spec_ok _).mpr rfl
                                                            · intro r hr
                                                              exact ⟨some hb,h_hb,hr⟩
                                                        · intro r hr
                                                          exact ⟨some k,h_k,hr⟩
                                                    · intro r hr
                                                      exact ⟨some h,h_h,hr⟩
                                                · intro r hr
                                                  exact ⟨some c,h_c,hr⟩
                                            · intro r hr
                                              exact ⟨some tmp,h_tmp,hr⟩
                                        · intro r hr
                                          exact ⟨some tw,h_tw,hr⟩
                                    · intro r hr
                                      exact ⟨some ha,h_ha,hr⟩
                                · intro r hr
                                  exact ⟨some t,h_t,hr⟩
                            · intro r hr
                              exact ⟨some w,h_w,hr⟩
                        · intro r hr
                          exact ⟨some u,h_u,hr⟩
                    · intro r hr
                      exact ⟨cr,h_cr,hr⟩
                  · intro r hr
                    exact ⟨some cr0,h_cr0,hr⟩
              · intro r hr
                exact ⟨gb,h_gb,hr⟩
            · intro r hr
              exact ⟨some gb0,h_gb0,hr⟩
        · intro r hr
          exact ⟨some iv,h_iv,hr⟩
    · intro r hr
      exact ⟨some v,h_v,hr⟩

theorem div_full_refinement (a b da db : U64) : exact_div_jet a b da db ⦃ r =>
    DivJetPolicy a b da db r ∧
    BinaryRealPost (fun _ y => y ≠ 0) divModel (·/·) (fun _ y => 1/y) (fun x y => -x/y^2) a b da db r ⦄ :=
  WP.spec_and (div_policy_spec a b da db) (exact_div_refinement a b da db)

end AxiomADResearch.NativeExactArithmeticAdmission
