import FusedNormalSchedule

namespace AxiomADResearch.GuardedNormalRewrite
open scoped BigOperators
open FusedNormalSchedule (fusedValue fused_value_correct)

/-- A small exact-real region language for the normal primitive pattern.
    Not the raw V3 wire parser. Leaves are the three already broadcast lanes;
    their width and origin witnesses must be supplied by a caller. -/
inductive Lane where
  | obs | mean | scale
  | neg (a : Lane) | add (a b : Lane) | mul (a b : Lane)
  | inv (a : Lane) | square (a : Lane) | log (a : Lane)
  deriving DecidableEq, Repr

noncomputable def Lane.eval (y m s : ℝ) : Lane → ℝ
  | .obs => y | .mean => m | .scale => s
  | .neg a => -a.eval y m s
  | .add a b => a.eval y m s + b.eval y m s
  | .mul a b => a.eval y m s * b.eval y m s
  | .inv a => (a.eval y m s)⁻¹
  | .square a => (a.eval y m s)^2
  | .log a => Real.log (a.eval y m s)

inductive Region where
  | zero | normalizer | sum (a : Lane)
  | negHalf (a : Region) | sub (a b : Region)
  deriving DecidableEq, Repr

noncomputable def Region.eval (y m s : Fin n → ℝ) (c : ℝ) : Region → ℝ
  | .zero => 0
  | .normalizer => (n : ℝ)*c
  | .sum a => ∑ i, a.eval (y i) (m i) (s i)
  | .negHalf a => -(1/2 : ℝ)*a.eval y m s c
  | .sub a b => a.eval y m s c - b.eval y m s c

structure Mask where
  logScale : Bool
  constant : Bool
  deriving DecidableEq, Repr

/-- Masks are extracted from syntax, never from numeric gradient values.
    Whether dropping the terms was appropriate for the Stan target mode is
    a separate frontend obligation. -/
def source (m : Mask) : Region :=
  .sub (.sub (.negHalf (.sum (.square (.mul (.add .obs (.neg .mean)) (.inv .scale)))))
    (if m.logScale then .sum (.log .scale) else .zero))
    (if m.constant then .normalizer else .zero)

def recognize (r : Region) : Option Mask :=
  if r = source ⟨true,true⟩ then some ⟨true,true⟩
  else if r = source ⟨true,false⟩ then some ⟨true,false⟩
  else if r = source ⟨false,true⟩ then some ⟨false,true⟩
  else if r = source ⟨false,false⟩ then some ⟨false,false⟩
  else none

theorem recognize_sound (r : Region) (m : Mask) (h : recognize r = some m) : r = source m := by
  unfold recognize at h
  by_cases h1 : r = source ⟨true,true⟩
  · rw [ite_eq_left h1] at h
    injection h with he
    rw [← he]; exact h1
  by_cases h2 : r = source ⟨true,false⟩
  · rw [ite_eq_right h1,ite_eq_left h2] at h
    injection h with he
    rw [← he]; exact h2
  by_cases h3 : r = source ⟨false,true⟩
  · rw [ite_eq_right h1,ite_eq_right h2,ite_eq_left h3] at h
    injection h with he
    rw [← he]; exact h3
  by_cases h4 : r = source ⟨false,false⟩
  · rw [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_left h4] at h
    injection h with he
    rw [← he]; exact h4
  · rw [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4] at h
    contradiction

theorem recognize_complete (m : Mask) : recognize (source m) = some m := by
  cases m with
  | mk l c => cases l <;> cases c <;> decide

noncomputable def fused (m : Mask) (y a s : Fin n → ℝ) (c : ℝ) : ℝ :=
  fusedValue y a s (if m.logScale then 1 else 0) (if m.constant then c else 0)

theorem source_value (m : Mask) (y a s : Fin n → ℝ) (c : ℝ) :
    (source m).eval y a s c = fused m y a s c := by
  cases m with
  | mk l k =>
    cases l <;> cases k <;>
      simp [source, Region.eval, Lane.eval, fused, fusedValue,
        FusedNormalSchedule.reduce_correct, sub_eq_add_neg, div_eq_mul_inv]

noncomputable def rewrite (r : Region) (y a s : Fin n → ℝ) (c : ℝ) : ℝ :=
  match recognize r with
  | some m => fused m y a s c
  | none => r.eval y a s c

theorem rewrite_value (r : Region) (y a s : Fin n → ℝ) (c : ℝ) :
    rewrite r y a s c = r.eval y a s c := by
  unfold rewrite
  split
  · rename_i m h
    rw [recognize_sound r m h, source_value]
  · rfl

/-- Preserve the original guard even when a downstream user is inactive.
    The guard is supplied, so this does not assert that a Rust matcher
    recovered every source guard. -/
noncomputable def checked (guard : Bool) (value : ℝ) : Option ℝ :=
  if guard then some value else none

theorem checked_rewrite (r : Region) (y a s : Fin n → ℝ) (c : ℝ) (guard : Bool) :
    checked guard (rewrite r y a s c) = checked guard (r.eval y a s c) := by
  rw [rewrite_value]

theorem rejected_unchanged (r : Region) (h : recognize r = none) (y a s : Fin n → ℝ) (c : ℝ) :
    rewrite r y a s c = r.eval y a s c := by simp [rewrite,h]

/-- Arbitrary outer function includes shared consumers, other model terms,
    transforms, and any fixed output seed. The equality is global, not just
    agreement at one test point. -/
theorem contextual_value {P : Type} (r : Region) (y a s : P → Fin n → ℝ) (c : ℝ)
    (ctx : P → ℝ → ℝ) :
    (fun p => ctx p (rewrite r (y p) (a p) (s p) c)) =
      (fun p => ctx p (r.eval (y p) (a p) (s p) c)) := by
  funext p
  rw [rewrite_value]

theorem contextual_derivatives {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (r : Region) (y a s : P → Fin n → ℝ) (c : ℝ) (ctx : P → ℝ → ℝ) :
    fderiv ℝ (fun p => ctx p (rewrite r (y p) (a p) (s p) c)) =
      fderiv ℝ (fun p => ctx p (r.eval (y p) (a p) (s p) c)) ∧
    fderiv ℝ (fderiv ℝ (fun p => ctx p (rewrite r (y p) (a p) (s p) c))) =
      fderiv ℝ (fderiv ℝ (fun p => ctx p (r.eval (y p) (a p) (s p) c))) := by
  rw [contextual_value]
  exact ⟨rfl,rfl⟩

theorem contextual_checked {P Q : Type} (r : Region) (y a s : P → Fin n → ℝ) (c : ℝ)
    (guard : P → Bool) (ctx : P → ℝ → Option Q) (p : P) :
    (checked (guard p) (rewrite r (y p) (a p) (s p) c)).bind (ctx p) =
      (checked (guard p) (r.eval (y p) (a p) (s p) c)).bind (ctx p) := by
  rw [checked_rewrite]

end AxiomADResearch.GuardedNormalRewrite
