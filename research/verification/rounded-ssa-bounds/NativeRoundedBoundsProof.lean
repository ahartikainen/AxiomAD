import NativeRoundedEndpointProof

/-! Native interval construction, domain checks and sign reversal. All claims
    here concern the finite-word rank, not yet real rounding error. -/
namespace AxiomADResearch.NativeRoundedBoundsProof
open Aeneas Aeneas.Std Result native_guards RoundedWordOrder NativeRoundedEndpointProof
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

abbrev Bounded := rounded_ssa.BoundedWord

def valid (b : Bounded) : Prop :=
  finite b.estimate.bv ∧ finite b.lower.bv ∧ finite b.upper.bv ∧
  rank b.lower.bv ≤ rank b.estimate.bv ∧ rank b.estimate.bv ≤ rank b.upper.bv

def containsRank (b : Bounded) (x : Int) : Prop :=
  rank b.lower.bv ≤ x ∧ x ≤ rank b.upper.bv

theorem point_complete (w : U64) : rounded_ssa.BoundedWord.point w ⦃ r =>
    (r = none ↔ ¬ finite w.bv) ∧
    ∀ b, r = some b → b.estimate = w ∧ b.lower = w ∧ b.upper = w ∧ valid b ⦄ := by
  unfold rounded_ssa.BoundedWord.point
  apply WP.spec_bind (finite_spec w)
  intro o ho
  subst o
  by_cases hf : finite w.bv
  · rw [ite_eq_left hf]
    apply (WP.spec_ok _).mpr
    exact ⟨⟨fun h=>by contradiction,fun h=>False.elim (h hf)⟩,fun b h => by cases h; exact ⟨rfl,rfl,rfl,hf,hf,hf,Int.le_refl _,Int.le_refl _⟩⟩
  · rw [ite_eq_right hf]
    apply (WP.spec_ok _).mpr
    exact ⟨⟨fun _=>hf,fun _=>rfl⟩,fun _ h=>by contradiction⟩

theorem min_finite (a b : Word) (ha : finite a) (hb : finite b) : finite (minWord a b) := by
  unfold minWord
  split <;> assumption

theorem max_finite (a b : Word) (ha : finite a) (hb : finite b) : finite (maxWord a b) := by
  unfold maxWord
  split <;> assumption

/-- Exact rejection policy for padding; in particular a finite extreme can
    reject even though the unpadded nominal result is finite. -/
def rejects (estimate lo hi : U64) : Prop :=
  ¬ finite estimate.bv ∨ (¬ finite lo.bv ∨ rank lo.bv = -(infinity : Int)+1) ∨
    (¬ finite hi.bv ∨ rank hi.bv = (infinity : Int)-1)

theorem bounds_complete (estimate lo hi : U64) :
    rounded_ssa.BoundedWord.bounds estimate lo hi ⦃ r =>
    (r = none ↔ rejects estimate lo hi) ∧
    ∀ b, r = some b → b.estimate = estimate ∧ valid b ∧
      rank b.lower.bv ≤ rank lo.bv-1 ∧ rank hi.bv+1 ≤ rank b.upper.bv ⦄ := by
  unfold rounded_ssa.BoundedWord.bounds
  apply WP.spec_bind (finite_spec estimate)
  intro o ho
  subst o
  by_cases he : finite estimate.bv
  · simp only [he,ite_true]
    apply WP.spec_bind (down_complete lo)
    intro dl hd
    cases dl with
    | none =>
      have hn := hd.1.mp rfl
      apply (WP.spec_ok _).mpr
      exact ⟨⟨fun _ => Or.inr (Or.inl hn),fun _=>rfl⟩,fun _ h=>by contradiction⟩
    | some l =>
      have hn : ¬ (¬ finite lo.bv ∨ rank lo.bv=-(infinity : Int)+1) :=
        fun h => by have hx := hd.1.mpr h; contradiction
      obtain ⟨hl,hrl⟩ := hd.2 l rfl
      apply WP.spec_bind (min_spec l estimate)
      intro lb hb
      apply WP.spec_bind (up_complete hi)
      intro du hu
      cases du with
      | none =>
        have hnone := hu.1.mp rfl
        apply (WP.spec_ok _).mpr
        exact ⟨⟨fun _=>Or.inr (Or.inr hnone),fun _=>rfl⟩,fun _ h=>by contradiction⟩
      | some u =>
        have hnone : ¬ (¬ finite hi.bv ∨ rank hi.bv=(infinity : Int)-1) :=
          fun h => by have hx := hu.1.mpr h; contradiction
        obtain ⟨huf,hru⟩ := hu.2 u rfl
        apply WP.spec_bind (max_spec u estimate)
        intro ub hub
        have hmin := min_rank l.bv estimate.bv
        have hmax := max_rank u.bv estimate.bv
        rw [←hb] at hmin
        rw [←hub] at hmax
        apply (WP.spec_ok _).mpr
        refine ⟨⟨fun h=>by contradiction,fun h=>False.elim ?_⟩,?_⟩
        · rcases h with h | h | h
          · exact h he
          · exact hn h
          · exact hnone h
        · intro b h
          cases h
          exact ⟨rfl,⟨he,by rw [hb]; exact min_finite _ _ hl he,
            by rw [hub]; exact max_finite _ _ huf he,hmin.2,hmax.2⟩,
            by rw [←hrl]; exact hmin.1,by rw [←hru]; exact hmax.1⟩
  · rw [ite_eq_right he]
    apply (WP.spec_ok _).mpr
    exact ⟨⟨fun _=>Or.inl he,fun _=>rfl⟩,fun _ h=>by contradiction⟩

/-- Every rank between the two padded endpoints is included. This statement
    also covers estimates outside the original rounded endpoint range. -/
theorem bounds_contains (estimate lo hi : U64) :
    rounded_ssa.BoundedWord.bounds estimate lo hi ⦃ r =>
      ∀ b, r = some b → ∀ x : Int, rank lo.bv-1 ≤ x → x ≤ rank hi.bv+1 → containsRank b x ⦄ := by
  apply WP.spec_mono (bounds_complete estimate lo hi)
  intro r hr b hb x hx hy
  obtain ⟨_,_,hl,hu⟩ := hr.2 b hb
  exact ⟨Int.le_trans hl hx,Int.le_trans hy hu⟩

theorem key_zero_upper (w : Word) : orderKey w ≤ orderKey 0#64 ↔ rank w ≤ 0 := by
  have hz : (orderKey 0#64).toNat = 9223372036854775808 := by decide
  rw [BitVec.le_def,order_key_nat,hz]
  unfold rank rankNat sign modulus
  have hw := w.isLt
  change w.toNat < 18446744073709551616 at hw
  by_cases h : w.toNat < 9223372036854775808 <;> simp only [h,ite_true,ite_false] <;> omega

theorem key_zero_lower (w : Word) : orderKey 0x8000000000000000#64 ≤ orderKey w ↔ 0 ≤ rank w := by
  have hz : (orderKey 0x8000000000000000#64).toNat = 9223372036854775807 := by decide
  rw [BitVec.le_def,order_key_nat w,hz]
  unfold rank rankNat sign modulus
  have hw := w.isLt
  change w.toNat < 18446744073709551616 at hw
  by_cases h : w.toNat < 9223372036854775808 <;> simp only [h,ite_true,ite_false] <;> omega

theorem contains_zero_complete (b : Bounded) : rounded_ssa.BoundedWord.contains_zero b ⦃ r =>
    r = true ↔ containsRank b 0 ⦄ := by
  unfold rounded_ssa.BoundedWord.contains_zero
  apply WP.spec_bind (key_spec b.lower)
  intro l hl
  apply WP.spec_bind (key_spec 0#u64)
  intro z hz
  have hle : l ≤ z ↔ rank b.lower.bv ≤ 0 := by
    rw [UScalar.le_equiv,←UScalar.bv_toNat l,←UScalar.bv_toNat z]
    change l.bv.toNat ≤ z.bv.toNat ↔ _
    rw [congrArg BitVec.toNat hl,congrArg BitVec.toNat hz]
    exact key_zero_upper _
  split
  next h =>
    apply WP.spec_bind (key_spec b.upper)
    intro u hu
    rw [sign_result]
    simp only [bind_tc_ok]
    apply WP.spec_bind (key_spec 9223372036854775808#u64)
    intro q hq
    apply (WP.spec_ok _).mpr
    have hge : q ≤ u ↔ 0 ≤ rank b.upper.bv := by
      rw [UScalar.le_equiv,←UScalar.bv_toNat q,←UScalar.bv_toNat u]
      change q.bv.toNat ≤ u.bv.toNat ↔ _
      rw [congrArg BitVec.toNat hq,congrArg BitVec.toNat hu]
      exact key_zero_lower _
    simp only [decide_eq_true_eq,containsRank,hle.mp h,true_and]
    exact hge
  next h =>
    apply (WP.spec_ok _).mpr
    exact ⟨fun hh=>by contradiction,fun hh=>False.elim (h (hle.mpr hh.1))⟩

theorem positive_complete (b : Bounded) : rounded_ssa.BoundedWord.positive b ⦃ r => r = true ↔ 0 < rank b.lower.bv ⦄ := by
  unfold rounded_ssa.BoundedWord.positive
  apply WP.spec_bind (key_spec b.lower)
  intro l hl
  apply WP.spec_bind (key_spec 0#u64)
  intro z hz
  apply (WP.spec_ok _).mpr
  simp only [decide_eq_true_eq]
  have hle : l ≤ z ↔ rank b.lower.bv ≤ 0 := by
    rw [UScalar.le_equiv,←UScalar.bv_toNat l,←UScalar.bv_toNat z]
    change l.bv.toNat ≤ z.bv.toNat ↔ _
    rw [congrArg BitVec.toNat hl,congrArg BitVec.toNat hz]
    exact key_zero_upper _
  change z < l ↔ 0 < rank b.lower.bv
  rw [←not_le,←not_le,hle]

/-- Raw sign reversal, independent of the extracted operation. -/
def flipped (n : Nat) : Nat := if n < sign then n + sign else n - sign

theorem negate_word_spec (w : U64) : negate_word w ⦃ r => r.val = flipped w.val ⦄ := by
  have hs : (9223372036854775808#u64).val = sign := by decide
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  have hw : w.val < 18446744073709551616 := w.hBounds
  unfold negate_word flipped
  split
  next h =>
    have hh : (9223372036854775808#u64).val ≤ w.val := h
    have hb : sign ≤ w.val := by rwa [hs] at hh
    apply WP.spec_mono (U64.sub_spec (x := w) (y := 9223372036854775808#u64) (by rwa [hs]))
    intro r hr
    rw [hr.1,hs,ite_eq_right (Nat.not_lt.mpr hb)]
  next h =>
    have hb : w.val < sign := by
      have hh : ¬ (9223372036854775808#u64).val ≤ w.val := h
      rw [hs] at hh
      omega
    have bound : w.val + (9223372036854775808#u64).val ≤ U64.max := by
      rw [hs,hmax]
      unfold sign at *
      omega
    apply WP.spec_mono (U64.add_spec (x := w) (y := 9223372036854775808#u64) bound)
    intro r hr
    rw [hr,hs,ite_eq_left hb]

theorem flip_rank (w q : U64) (h : q.val = flipped w.val) :
    finite q.bv ↔ finite w.bv := by
  have hw : w.val < 18446744073709551616 := w.hBounds
  change finiteNat q.val ↔ finiteNat w.val
  rw [h]
  unfold flipped finiteNat sign infinity
  split <;> omega

theorem flip_rank_neg (w q : U64) (h : q.val = flipped w.val) :
    rank q.bv = -rank w.bv := by
  have hw : w.val < 18446744073709551616 := w.hBounds
  change rankNat q.val = -rankNat w.val
  rw [h]
  unfold flipped rankNat sign
  by_cases hs : w.val < 9223372036854775808
  · have hh : ¬w.val+9223372036854775808<9223372036854775808 := by omega
    simp only [hs,hh,ite_true,ite_false]
    omega
  · have hh : w.val-9223372036854775808<9223372036854775808 := by omega
    simp only [hs,hh,ite_true,ite_false]
    omega

theorem neg_complete (b : Bounded) : rounded_ssa.BoundedWord.neg b ⦃ r =>
    rank r.estimate.bv = -rank b.estimate.bv ∧
    rank r.lower.bv = -rank b.upper.bv ∧ rank r.upper.bv = -rank b.lower.bv ∧
    (valid r ↔ valid b) ⦄ := by
  unfold rounded_ssa.BoundedWord.neg
  apply WP.spec_bind (negate_word_spec b.estimate)
  intro e he
  apply WP.spec_bind (negate_word_spec b.upper)
  intro l hl
  apply WP.spec_bind (negate_word_spec b.lower)
  intro u hu
  apply (WP.spec_ok _).mpr
  have he' := flip_rank_neg b.estimate e he
  have hl' := flip_rank_neg b.upper l hl
  have hu' := flip_rank_neg b.lower u hu
  refine ⟨he',hl',hu',?_⟩
  unfold valid
  dsimp only
  rw [flip_rank _ _ he,flip_rank _ _ hl,flip_rank _ _ hu,he',hl',hu']
  constructor <;> intro h <;> obtain ⟨h1,h2,h3,h4,h5⟩ := h <;>
    exact ⟨h1,h3,h2,by omega,by omega⟩

end AxiomADResearch.NativeRoundedBoundsProof
