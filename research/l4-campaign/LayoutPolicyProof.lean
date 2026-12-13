import LayoutPolicy
open Aeneas Aeneas.Std Result layout_policy
namespace AxiomAD.L4Campaign.NativeLayoutPolicy
set_option autoImplicit false
set_option maxHeartbeats 3000000

def limit : Nat := 1048576
private theorem limit_val : LIMIT.val = limit := by simp [LIMIT,limit]
private theorem limit_max : limit ≤ Usize.max := by rw [← limit_val]; scalar_tac

def boundedPost (n : Nat) (o : Option Usize) : Prop :=
  match o with
  | some v => v.val = n ∧ n ≤ limit
  | none => limit < n

theorem bounded_mul_spec (a b : Usize) : bounded_mul a b ⦃ o => boundedPost (a.val * b.val) o ⦄ := by
  have h := Usize.checked_mul_bv_spec a b
  cases hc : Usize.checked_mul a b with
  | none =>
    rw [hc] at h
    simp [bounded_mul,hc,Aeneas.Std.lift,boundedPost]
    exact lt_of_le_of_lt limit_max h
  | some v =>
    rw [hc] at h
    by_cases hv : v.val ≤ LIMIT.val
    · have hbound : a.val * b.val ≤ LIMIT.val := by simpa [h.2.1] using hv
      simp [bounded_mul,hc,Aeneas.Std.lift,boundedPost,h.2.1,← limit_val,hbound]
    · simp [bounded_mul,hc,Aeneas.Std.lift,hv,boundedPost,← limit_val]
      simpa [h.2.1] using hv

theorem bounded_add_spec (a b : Usize) : bounded_add a b ⦃ o => boundedPost (a.val + b.val) o ⦄ := by
  have h := Usize.checked_add_bv_spec a b
  cases hc : Usize.checked_add a b with
  | none =>
    rw [hc] at h
    simp [bounded_add,hc,Aeneas.Std.lift,boundedPost]
    exact lt_of_le_of_lt limit_max h
  | some v =>
    rw [hc] at h
    by_cases hv : v.val ≤ LIMIT.val
    · have hbound : a.val + b.val ≤ LIMIT.val := by simpa [h.2.1] using hv
      simp [bounded_add,hc,Aeneas.Std.lift,boundedPost,h.2.1,← limit_val,hbound]
    · simp [bounded_add,hc,Aeneas.Std.lift,hv,boundedPost,← limit_val]
      simpa [h.2.1] using hv

def rowAdmitted (r s c span : Nat) : Prop :=
  c < s ∧ span ≤ limit ∧ r*s+c < span

def rowPost (r s c span : Nat) (o : Option Usize) : Prop :=
  match o with
  | none => ¬ rowAdmitted r s c span
  | some v => rowAdmitted r s c span ∧ v.val = r*s+c

theorem row_major_spec (r s c span : Usize) :
    row_major r s c span ⦃ o => rowPost r.val s.val c.val span.val o ⦄ := by
  unfold row_major
  split
  next h => simp [rowPost,rowAdmitted]; scalar_tac
  next hc =>
    split
    next h => simp [rowPost,rowAdmitted,← limit_val]; scalar_tac
    next hs =>
      have hc' : c.val < s.val := by scalar_tac
      have hs' : span.val ≤ limit := by rw [← limit_val]; scalar_tac
      apply WP.spec_bind (bounded_mul_spec r s)
      intro base hb
      cases base with
      | none => simp [rowPost,rowAdmitted,boundedPost] at *; omega
      | some base =>
        change base.val = r.val*s.val ∧ _ at hb
        apply WP.spec_bind (bounded_add_spec base c)
        intro idx hi
        cases idx with
        | none => simp [rowPost,rowAdmitted,boundedPost] at *; omega
        | some idx =>
          change idx.val = base.val+c.val ∧ _ at hi
          change (if idx >= span then ok none else ok (some idx)) ⦃ o => rowPost r.val s.val c.val span.val o ⦄
          split <;> simp [rowPost,rowAdmitted] <;> scalar_tac

def offsetAdmitted (base idx span : Nat) : Prop := span ≤ limit ∧ base+idx < span

def offsetPost (base idx span : Nat) (o : Option Usize) : Prop :=
  match o with
  | none => ¬ offsetAdmitted base idx span
  | some v => offsetAdmitted base idx span ∧ v.val = base+idx

theorem offset_index_spec (base idx span : Usize) :
    offset_index base idx span ⦃ o => offsetPost base.val idx.val span.val o ⦄ := by
  unfold offset_index
  split
  next h => simp [offsetPost,offsetAdmitted,← limit_val]; scalar_tac
  next h =>
    have hs : span.val ≤ limit := by rw [← limit_val]; scalar_tac
    apply WP.spec_bind (bounded_add_spec base idx)
    intro pos hp
    cases pos with
    | none => simp [offsetPost,offsetAdmitted,boundedPost] at *; omega
    | some pos =>
      change pos.val = base.val+idx.val ∧ _ at hp
      change (if pos >= span then ok none else ok (some pos)) ⦃ o => offsetPost base.val idx.val span.val o ⦄
      split <;> simp [offsetPost,offsetAdmitted] <;> scalar_tac

def stepAdmitted (inputs emitted a b : Nat) : Prop :=
  inputs+emitted < limit ∧ a < inputs+emitted ∧ b < inputs+emitted

def stepPost (inputs emitted a b : Nat) (o : Option Usize) : Prop :=
  match o with
  | none => ¬ stepAdmitted inputs emitted a b
  | some v => stepAdmitted inputs emitted a b ∧ v.val = inputs+emitted

theorem step_target_spec (inputs emitted a b : Usize) :
    step_target inputs emitted a b ⦃ o => stepPost inputs.val emitted.val a.val b.val o ⦄ := by
  unfold step_target
  apply WP.spec_bind (bounded_add_spec inputs emitted)
  intro t ht
  cases t with
  | none => simp [stepPost,stepAdmitted,boundedPost] at *; omega
  | some t =>
    change t.val = inputs.val+emitted.val ∧ _ at ht
    change (if t >= LIMIT then ok none else if a >= t then ok none else if b >= t then ok none else ok (some t)) ⦃ o => stepPost inputs.val emitted.val a.val b.val o ⦄
    split
    next h => simp [stepPost,stepAdmitted,← limit_val]; scalar_tac
    next h =>
      have hlim : t.val < limit := by rw [← limit_val]; scalar_tac
      split
      next h => simp [stepPost,stepAdmitted]; scalar_tac
      next h => split <;> simp [stepPost,stepAdmitted] <;> scalar_tac

end AxiomAD.L4Campaign.NativeLayoutPolicy
