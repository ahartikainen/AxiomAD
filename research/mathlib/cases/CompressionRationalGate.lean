import CompressionHvp
import Mathlib.Data.Rat.Cast.Order

namespace AxiomADResearch.CompressionRationalGate
open scoped BigOperators
open NormalCompressionCertificate
open CompressionHvp

/-- Compute exact statistics of represented input values, rather than
    subtracting two rounded Gram matrices. This is a certificate oracle;
    arbitrary precision may be expensive and is not the production kernel. -/
structure QStats (p : Nat) where
  yy : ℚ
  xy : Fin p → ℚ
  gram : Fin p → Fin p → ℚ

def statsQ (X : Fin n → Fin p → ℚ) (y : Fin n → ℚ) (tail : ℚ) : QStats p :=
  ⟨tail^2 + ∑ i, (y i)^2, fun j => ∑ i, X i j*y i, fun j k => ∑ i, X i j*X i k⟩

def QStats.real (a : QStats p) : Stats p :=
  ⟨a.yy, fun j => a.xy j, fun j k => a.gram j k⟩

theorem stats_exact (X : Fin n → Fin p → ℚ) (y : Fin n → ℚ) (tail : ℚ) :
    (statsQ X y tail).real = stats (fun i j => (X i j : ℝ)) (fun i => (y i : ℝ)) (tail : ℝ) := by
  dsimp [QStats.real,statsQ,stats]
  congr 1
  · push_cast
    rfl
  · funext j
    push_cast
    rfl
  · funext j k
    push_cast
    rfl

def rssQ (a q : QStats p) (B : Fin p → ℚ) : ℚ :=
  |a.yy-q.yy|+2*(∑ j, B j*|a.xy j-q.xy j|)+∑ j, ∑ k, B j*B k*|a.gram j k-q.gram j k|

def scoreQ (a q : QStats p) (B : Fin p → ℚ) (j : Fin p) : ℚ :=
  |a.xy j-q.xy j|+∑ k, B k*|a.gram j k-q.gram j k|

def gramQ (a q : QStats p) (D : Fin p → ℚ) (j : Fin p) : ℚ :=
  ∑ k, |a.gram j k-q.gram j k| * D k

theorem rss_budget_exact (a q : QStats p) (B : Fin p → ℚ) :
    (rssQ a q B : ℝ) = rssBudget a.real q.real (fun j => (B j : ℝ)) := by
  simp only [rssQ,rssBudget,QStats.real]
  push_cast
  rfl

theorem score_budget_exact (a q : QStats p) (B : Fin p → ℚ) (j : Fin p) :
    (scoreQ a q B j : ℝ) = scoreBudget a.real q.real (fun k => (B k : ℝ)) j := by
  simp only [scoreQ,scoreBudget,QStats.real]
  push_cast
  rfl

theorem gram_budget_exact (a q : QStats p) (D : Fin p → ℚ) (j : Fin p) :
    (gramQ a q D j : ℝ) = gramBudget a.real q.real (fun k => (D k : ℝ)) j := by
  simp only [gramQ,gramBudget,QStats.real]
  push_cast
  rfl

/-- Concrete checked pointwise admission for value and both gradient blocks.
    It uses the actual parameter box and scale; no division-by-zero or
    rank assumption is silently discharged. -/
def accept (a q : QStats p) (b B : Fin p → ℚ) (s tol : ℚ) : Bool :=
  decide (0 < s ∧ (∀ j, |b j| ≤ B j) ∧ rssQ a q B/(2*s^2) ≤ tol ∧
    (∀ j, scoreQ a q B j/s^2 ≤ tol) ∧ rssQ a q B/s^2 ≤ tol)

theorem accept_sound (a q : QStats p) (b B : Fin p → ℚ) (s tol : ℚ)
    (offset count : ℝ) (h : accept a q b B s tol = true) :
    let br := fun j => (b j : ℝ)
    let sr := (s : ℝ)
    |logTarget a.real br sr offset-logTarget q.real br sr offset| ≤ (tol : ℝ) ∧
    (∀ j, |betaScore a.real br sr j-betaScore q.real br sr j| ≤ (tol : ℝ)) ∧
    |logScaleScore a.real br sr count-logScaleScore q.real br sr count| ≤ (tol : ℝ) := by
  have h' := of_decide_eq_true h
  obtain ⟨hs,hb,hv,hg,hl⟩ := h'
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hb' (j : Fin p) : |(b j : ℝ)| ≤ (B j : ℝ) := by exact_mod_cast hb j
  dsimp only
  constructor
  · apply (target_error a.real q.real _ _ hb' _ offset hs').trans
    rw [← rss_budget_exact]
    exact_mod_cast hv
  constructor
  · intro j
    apply (beta_score_error a.real q.real _ _ hb' _ hs' j).trans
    rw [← score_budget_exact]
    exact_mod_cast hg j
  · apply (log_scale_score_error a.real q.real _ _ hb' _ count hs').trans
    rw [← rss_budget_exact]
    exact_mod_cast hl

/-- The HVP certificate checks the direction box in addition to the parameter
    box. Its budgets are constructed from exact rational statistics. -/
def acceptHvp (a q : QStats p) (b B d D : Fin p → ℚ) (s dl tol : ℚ) : Bool :=
  decide (0 < s ∧ (∀ j, |b j| ≤ B j) ∧ (∀ j, |d j| ≤ D j) ∧
    (∀ j, (gramQ a q D j+2*|dl| * scoreQ a q B j)/s^2 ≤ tol) ∧
    (2*(∑ j, scoreQ a q B j*D j)+2*|dl| * rssQ a q B)/s^2 ≤ tol)

theorem accept_hvp_sound (a q : QStats p) (b B d D : Fin p → ℚ) (s dl tol : ℚ)
    (h : acceptHvp a q b B d D s dl tol = true) :
    let br := fun j => (b j : ℝ)
    let dr := fun j => (d j : ℝ)
    (∀ j, |betaHvp a.real br dr (s : ℝ) (dl : ℝ) j-
      betaHvp q.real br dr (s : ℝ) (dl : ℝ) j| ≤ (tol : ℝ)) ∧
    |logScaleHvp a.real br dr (s : ℝ) (dl : ℝ)-
      logScaleHvp q.real br dr (s : ℝ) (dl : ℝ)| ≤ (tol : ℝ) := by
  obtain ⟨hs,hb,hd,hv,hl⟩ := of_decide_eq_true h
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hb' (j : Fin p) : |(b j : ℝ)| ≤ (B j : ℝ) := by exact_mod_cast hb j
  have hd' (j : Fin p) : |(d j : ℝ)| ≤ (D j : ℝ) := by exact_mod_cast hd j
  dsimp only
  constructor
  · intro j
    apply (beta_hvp_error a.real q.real _ _ _ _ hb' hd' _ _ hs' j).trans
    rw [← gram_budget_exact,← score_budget_exact]
    exact_mod_cast hv j
  · apply (log_scale_hvp_error a.real q.real _ _ _ _ hb' hd' _ _ hs').trans
    simp only [← rss_budget_exact,← score_budget_exact]
    exact_mod_cast hl

/-- Retain the data identity in the exact reference cache. A hash can be a
    prefilter, not the proof of equality of mutable input contents. -/
structure Cache (n p : Nat) where
  x : Fin n → Fin p → ℚ
  y : Fin n → ℚ
  tail : ℚ
  value : QStats p
  correct : value = statsQ x y tail

def prepare (X : Fin n → Fin p → ℚ) (y : Fin n → ℚ) (tail : ℚ) : Cache n p :=
  ⟨X,y,tail,statsQ X y tail,rfl⟩

def reuse (c : Cache n p) (X : Fin n → Fin p → ℚ) (y : Fin n → ℚ) (tail : ℚ) : Option (QStats p) :=
  if c.x = X ∧ c.y = y ∧ c.tail = tail then some c.value else none

theorem reuse_sound (c : Cache n p) (X : Fin n → Fin p → ℚ) (y : Fin n → ℚ) (tail : ℚ)
    (v : QStats p) (h : reuse c X y tail = some v) : v = statsQ X y tail := by
  unfold reuse at h
  split at h
  · rename_i he
    injection h with hv
    rw [← hv,c.correct,he.1,he.2.1,he.2.2]
  · contradiction

theorem reuse_same (X : Fin n → Fin p → ℚ) (y : Fin n → ℚ) (tail : ℚ) :
    reuse (prepare X y tail) X y tail = some (statsQ X y tail) := by
  simp [reuse,prepare]

end AxiomADResearch.CompressionRationalGate

open AxiomADResearch.CompressionRationalGate in
#eval show IO Unit from do
  let y : Fin 2 → ℚ := fun i => if i.val = 0 then 3 else 4
  let X : Fin 2 → Fin 1 → ℚ := fun i _ => y i
  let a := statsQ X y 0
  let q := statsQ (fun (_ : Fin 1) (_ : Fin 1) => (5 : ℚ)) (fun _ => 5) 0
  let bad := statsQ (fun (_ : Fin 1) (_ : Fin 1) => (4 : ℚ)) (fun _ => 5) 0
  let b : Fin 1 → ℚ := fun _ => 1/2
  let B : Fin 1 → ℚ := fun _ => 1
  unless accept a q b B 1 0 && acceptHvp a q b B b B 1 1 0 &&
      !(accept a bad b B 1 0) && !(accept a q b B 0 0) &&
      (reuse (prepare X y 0) X y 0).isSome &&
      (reuse (prepare X y 0) X (fun _ => 0) 0).isNone do
    throw (IO.userError "compression admission fixture")
  IO.println "PASS exact 3-4-5 compression, HVP, stale cache and guard rejection fixtures"
