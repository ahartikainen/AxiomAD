import NativeV4ReverseArrivals

open Aeneas Aeneas.Std Result ControlFlow

namespace AxiomADResearch.NativeV4ReverseReads
open native_guards AxiomADResearch.NativeV4GraphActivity AxiomADResearch.NativeV4ForwardLifetimes

/-- Independent read-set contract: a cross derivative needs the other
    operand, the norm needs its first operand, and softmax needs its output. -/
def needed (kind : PrimalReadKind) (row : ActivityRow) (r j : Nat) (aa ab : Bool) : Prop :=
  match kind with
  | .None => False
  | .Cross => (ab = true ∧ names row.a j) ∨ (aa = true ∧ names row.b j)
  | .First => names row.a j
  | .Output => j = r

theorem reverse_primal_reads_spec (kind : PrimalReadKind) (row : ActivityRow) (r : Usize) (aa ab : Bool) :
    reverse_primal_reads kind row r aa ab ⦃ out => ∀ j, readsRegister out j ↔ needed kind row r.val j aa ab ⦄ := by
  cases kind <;> cases aa <;> cases ab <;> simp [reverse_primal_reads,readsRegister,needed,names]

theorem cross_read_left (row : ActivityRow) (r : Usize) (aa : Bool) :
    reverse_primal_reads .Cross row r aa true ⦃ out => ∀ j, names row.a j → readsRegister out j ⦄ := by
  apply WP.spec_mono (reverse_primal_reads_spec .Cross row r aa true)
  intro out h j hj
  exact (h j).mpr (Or.inl ⟨rfl,hj⟩)

theorem cross_read_right (row : ActivityRow) (r : Usize) (ab : Bool) :
    reverse_primal_reads .Cross row r true ab ⦃ out => ∀ j, names row.b j → readsRegister out j ⦄ := by
  apply WP.spec_mono (reverse_primal_reads_spec .Cross row r true ab)
  intro out h j hj
  exact (h j).mpr (Or.inr ⟨rfl,hj⟩)

theorem cross_inactive_reads_none (row : ActivityRow) (r : Usize) :
    reverse_primal_reads .Cross row r false false ⦃ out => ∀ j, ¬ readsRegister out j ⦄ := by
  apply WP.spec_mono (reverse_primal_reads_spec .Cross row r false false)
  intro out h j
  simp [h j,needed]

theorem norm_reads_operand (row : ActivityRow) (r : Usize) (aa ab : Bool) :
    reverse_primal_reads .First row r aa ab ⦃ out => ∀ j, readsRegister out j ↔ names row.a j ⦄ := by
  apply WP.spec_mono (reverse_primal_reads_spec .First row r aa ab)
  intro out h j; exact h j

theorem softmax_reads_output (row : ActivityRow) (r : Usize) (aa ab : Bool) :
    reverse_primal_reads .Output row r aa ab ⦃ out => ∀ j, readsRegister out j ↔ j = r.val ⦄ := by
  apply WP.spec_mono (reverse_primal_reads_spec .Output row r aa ab)
  intro out h j; exact h j

theorem cached_score_reads_no_primal (row : ActivityRow) (r : Usize) (aa ab : Bool) :
    reverse_primal_reads .None row r aa ab ⦃ out => ∀ j, ¬ readsRegister out j ⦄ := by
  apply WP.spec_mono (reverse_primal_reads_spec .None row r aa ab)
  intro out h j; exact fun hj => (h j).mp hj

private theorem name_before (a : Option Usize) (r j : Nat) (ha : before r a) (hn : names a j) : j < r := by
  cases a <;> simp [names,before] at ha hn; omega

/-- A valid descriptor reads only existing primal registers at reverse time. -/
theorem reverse_reads_bounded (kind : PrimalReadKind) (row : ActivityRow) (r : Usize) (aa ab : Bool)
    (hprior : rowBefore r.val row) :
    reverse_primal_reads kind row r aa ab ⦃ out => ∀ j, readsRegister out j → j ≤ r.val ⦄ := by
  apply WP.spec_mono (reverse_primal_reads_spec kind row r aa ab)
  intro out h j hj
  have hn := (h j).mp hj
  cases kind with
  | None => exact False.elim hn
  | Cross =>
    rcases hn with ⟨_,ha⟩ | ⟨_,hb⟩
    · exact Nat.le_of_lt (name_before row.a r.val j hprior.1 ha)
    · exact Nat.le_of_lt (name_before row.b r.val j hprior.2 hb)
  | First => exact Nat.le_of_lt (name_before row.a r.val j hprior.1 hn)
  | Output => exact Nat.le_of_eq hn

end AxiomADResearch.NativeV4ReverseReads
