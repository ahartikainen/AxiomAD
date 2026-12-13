import SeedPolicy
open Aeneas Aeneas.Std Result seed_policy
namespace AxiomAD.L4Campaign.NativeSeedPolicy
set_option autoImplicit false
set_option maxHeartbeats 3000000

def limit : Nat := 1048576
private theorem limit_val : LIMIT.val = limit := by simp [LIMIT,limit]
private theorem double_limit_max : 2 * limit ≤ Usize.max := by unfold limit; scalar_tac
private theorem limit_max : limit ≤ Usize.max := by rw [← limit_val]; scalar_tac

abbrev finiteSpec (w : U64) : Prop := w.val / 4503599627370496 % 2048 ≠ 2047

theorem finite_spec (word : U64) :
    finite word ⦃ r => r = decide (finiteSpec word) ⦄ := by
  unfold finite
  step as ⟨q,hq⟩
  step as ⟨r,hr⟩
  have hr' : r.val = word.val / 4503599627370496 % 2048 := by simpa [hq] using hr
  apply Bool.eq_iff_iff.mpr
  simp [bne_iff_ne, hr']

def maskPost (v d : U64) (active : Bool) (out : Option U64) : Prop :=
  match out with
  | none => ¬ (finiteSpec v ∧ finiteSpec d)
  | some w => finiteSpec v ∧ finiteSpec d ∧ w = (if active then d else 0#u64)

theorem mask_direction_spec (v d : U64) (active : Bool) :
    mask_direction v d active ⦃ out => maskPost v d active out ⦄ := by
  unfold mask_direction
  apply WP.spec_bind (finite_spec v)
  intro bv hv
  subst bv
  split
  next h =>
    have hv : finiteSpec v := of_decide_eq_true h
    apply WP.spec_bind (finite_spec d)
    intro bd hd
    subst bd
    split
    next h =>
      have hd : finiteSpec d := of_decide_eq_true h
      cases active <;> simp [maskPost, hv, hd]
    next h => simpa [maskPost, hv] using h
  next h => simp [maskPost, show ¬ finiteSpec v by simpa using h]

def tapeAdmitted (i a c s : Nat) : Prop := i = a ∧ 0 < i + c ∧ i + c ≤ limit ∧ s = i + c

def tapePost (i a c s : Nat) (o : Option Usize) : Prop :=
  match o with
  | none => ¬ tapeAdmitted i a c s
  | some t => tapeAdmitted i a c s ∧ t.val = i + c

theorem tape_len_spec (i a c s : Usize) :
    tape_len i a c s ⦃ o => tapePost i.val a.val c.val s.val o ⦄ := by
  unfold tape_len
  split
  next h => simp [tapePost, tapeAdmitted]; scalar_tac
  next h =>
    split
    next h => simp [tapePost, tapeAdmitted, ← limit_val]; scalar_tac
    next h =>
      split
      next h => simp [tapePost, tapeAdmitted, ← limit_val]; scalar_tac
      next h =>
        have hmax := double_limit_max
        have hl := limit_val
        step as ⟨t,ht⟩
        split
        next h => simp [tapePost,tapeAdmitted]; scalar_tac
        next h =>
          split
          next h => simp [tapePost,tapeAdmitted, ← limit_val]; scalar_tac
          next h =>
            split
            next h => simp [tapePost,tapeAdmitted]; scalar_tac
            next h => simp [tapePost,tapeAdmitted, ← limit_val]; scalar_tac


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

def perCell (k : Nat) : Nat := k + (k-1)
def extentTotal (r k c : Nat) : Nat := r*k + k*c + r*c*perCell k

def extentAdmitted (r k c : Nat) : Prop :=
  0 < r ∧ 0 < k ∧ 0 < c ∧ r ≤ limit ∧ k ≤ limit ∧ c ≤ limit ∧ extentTotal r k c ≤ limit

def extentPost (r k c : Nat) (o : Option (Usize × Usize × Usize × Usize × Usize)) : Prop :=
  match o with
  | none => ¬ extentAdmitted r k c
  | some (l,b,i,p,t) => extentAdmitted r k c ∧ l.val = r*k ∧ b.val = k*c ∧
      i.val = r*k+k*c ∧ p.val = perCell k ∧ t.val = extentTotal r k c

private theorem extent_outputs_le (r k c : Nat) (hk : 0 < k) : r*c ≤ extentTotal r k c := by
  have hp : 1 ≤ perCell k := by unfold perCell; omega
  have h := Nat.mul_le_mul_left (r*c) hp
  rw [Nat.mul_one] at h
  unfold extentTotal
  omega

theorem matmul_extent_spec (rows inner cols : Usize) :
    matmul_extent rows inner cols ⦃ o => extentPost rows.val inner.val cols.val o ⦄ := by
  unfold matmul_extent
  split
  next h => simp [extentPost,extentAdmitted]; scalar_tac
  next hr =>
    split
    next h => simp [extentPost,extentAdmitted]; scalar_tac
    next hk =>
      split
      next h => simp [extentPost,extentAdmitted]; scalar_tac
      next hc =>
        split
        next h => simp [extentPost,extentAdmitted,← limit_val]; scalar_tac
        next hrb =>
          split
          next h => simp [extentPost,extentAdmitted,← limit_val]; scalar_tac
          next hkb =>
            split
            next h => simp [extentPost,extentAdmitted,← limit_val]; scalar_tac
            next hcb =>
              have hkp : 0 < inner.val := by scalar_tac
              have houtputs := extent_outputs_le rows.val inner.val cols.val hkp
              have hmax := double_limit_max
              have hl := limit_val
              apply WP.spec_bind (bounded_mul_spec rows inner)
              intro l hleft
              cases l with
              | none => simp [extentPost,extentAdmitted,boundedPost,extentTotal] at *; omega
              | some l =>
                change l.val = rows.val * inner.val ∧ _ at hleft
                apply WP.spec_bind (bounded_mul_spec inner cols)
                intro b hright
                cases b with
                | none => simp [extentPost,extentAdmitted,boundedPost,extentTotal] at *; omega
                | some b =>
                  change b.val = inner.val * cols.val ∧ _ at hright
                  apply WP.spec_bind (bounded_add_spec l b)
                  intro i hinput
                  cases i with
                  | none => simp [extentPost,extentAdmitted,boundedPost,extentTotal] at *; omega
                  | some i =>
                    change i.val = l.val + b.val ∧ _ at hinput
                    step as ⟨pred,hpred⟩
                    step as ⟨per,hper⟩
                    have hp : per.val = perCell inner.val := by unfold perCell; scalar_tac
                    apply WP.spec_bind (bounded_mul_spec rows cols)
                    intro o ho
                    cases o with
                    | none => simp [extentPost,extentAdmitted,boundedPost] at *; omega
                    | some o =>
                      change o.val = rows.val * cols.val ∧ _ at ho
                      apply WP.spec_bind (bounded_mul_spec o per)
                      intro ops hops
                      cases ops with
                      | none =>
                        change limit < o.val * per.val at hops
                        rw [ho.1,hp] at hops
                        simp [extentPost,extentAdmitted,extentTotal]
                        omega
                      | some ops =>
                        change ops.val = o.val * per.val ∧ _ at hops
                        apply WP.spec_bind (bounded_add_spec i ops)
                        intro t ht
                        cases t with
                        | none =>
                          change limit < i.val + ops.val at ht
                          rw [hinput.1,hleft.1,hright.1,hops.1,ho.1,hp] at ht
                          simp [extentPost,extentAdmitted,extentTotal]
                          omega
                        | some t =>
                          change t.val = i.val + ops.val ∧ _ at ht
                          simp [extentPost,extentAdmitted,extentTotal,hleft.1,hright.1,hinput.1,hp,ht.1,hops.1,ho.1]
                          scalar_tac


def reductionInputs (n : Nat) (kind : Reduction) : Nat :=
  match kind with
  | .Mean => n + 1
  | .SampleSd => n + 2
  | _ => n

def reductionOps (n : Nat) (kind : Reduction) : Nat :=
  match kind with
  | .Mean => n
  | .SampleSd => 4*n+1
  | _ => n-1

def reductionAdmitted (n : Nat) (kind : Reduction) : Prop :=
  0 < n ∧ n ≤ limit ∧ (kind = .SampleSd → 2 ≤ n) ∧
  reductionInputs n kind + reductionOps n kind ≤ limit

def reductionPost (n : Nat) (kind : Reduction) (o : Option (Usize × Usize × Usize)) : Prop :=
  match o with
  | none => ¬ reductionAdmitted n kind
  | some (i,k,t) => reductionAdmitted n kind ∧ i.val = reductionInputs n kind ∧
    k.val = reductionOps n kind ∧ t.val = reductionInputs n kind + reductionOps n kind

theorem reduction_extent_spec (n : Usize) (kind : Reduction) :
    reduction_extent n kind ⦃ o => reductionPost n.val kind o ⦄ := by
  unfold reduction_extent
  split
  next h => simp [reductionPost,reductionAdmitted]; scalar_tac
  next hn =>
    split
    next h => simp [reductionPost,reductionAdmitted,← limit_val]; scalar_tac
    next hb =>
      have hmax : 5 * limit + 3 ≤ Usize.max := by unfold limit; scalar_tac
      have hl := limit_val
      cases kind
      all_goals
        repeat' first | step | split
        all_goals simp [reductionPost,reductionAdmitted,reductionInputs,reductionOps,← limit_val] at *
        all_goals scalar_tac

end AxiomAD.L4Campaign.NativeSeedPolicy
