import CertifiedInverseSearch
import ConvergentExponential

namespace AxiomADResearch.InverseBrackets
open BinaryRangeReduction CertifiedBisection AdaptiveCertificates CertifiedInverseSearch ConvergentExponential
open Filter Set
open scoped Topology
set_option maxHeartbeats 1000000

/-- Compare only when the entire enclosure is strictly on one side. -/
def compareBounds (b : Bounds) (p : ℚ) : Option Bool :=
  if b.hi < p then some true else if p < b.lo then some false else none

theorem compare_bounds_sound (b : Bounds) (p : ℚ) (x : ℝ) (hb : b.encloses x)
    (s : Bool) (h : compareBounds b p = some s) :
    if s then x < (p:ℝ) else (p:ℝ) < x := by
  unfold compareBounds at h
  split at h
  next hh =>
    cases h
    exact hb.2.trans_lt (by exact_mod_cast hh)
  next _ =>
    split at h
    next hh =>
      cases h
      exact (show (p:ℝ) < b.lo by exact_mod_cast hh).trans_le hb.1
    next _ => contradiction

theorem compare_bounds_eventual (f : ℕ → Bounds) (x : ℝ) (h : ConvergesTo f x) (p : ℚ)
    (hne : x ≠ (p:ℝ)) : ∀ᶠ n in atTop, ∃ s, compareBounds (f n) p = some s := by
  rcases lt_or_gt_of_ne hne with hx | hx
  · filter_upwards [h.hi_limit.eventually (Iio_mem_nhds hx)] with n hn
    have he : (f n).hi < p := by exact_mod_cast (show ((f n).hi:ℝ) < p from hn)
    exact ⟨true,by simp [compareBounds,he]⟩
  · filter_upwards [h.lo_limit.eventually (Ioi_mem_nhds hx)] with n hn
    have he : p < (f n).lo := by exact_mod_cast (show (p:ℝ) < (f n).lo from hn)
    have hh : ¬ (f n).hi < p := by
      have hw : (f n).lo ≤ (f n).hi := by exact_mod_cast (h.sound n).1.trans (h.sound n).2
      exact not_lt_of_ge (he.le.trans hw)
    exact ⟨false,by simp [compareBounds,he,hh]⟩

def sideAt (compare : ℚ → ℕ → Option Bool) (q : ℚ) (budget : ℕ) : Option Bool :=
  (seek (compare q) (fun _ => true) budget).map Prod.snd

theorem side_at_sound (compare : ℚ → ℕ → Option Bool) (z : ℝ) (hc : SoundCompare compare z)
    (q : ℚ) (budget : ℕ) (s : Bool) (h : sideAt compare q budget = some s) :
    if s then (q:ℝ) ≤ z else z ≤ (q:ℝ) := by
  unfold sideAt at h
  cases he : seek (compare q) (fun _ => true) budget with
  | none => simp [he] at h
  | some p =>
    simp [he] at h
    subst s
    exact hc _ _ _ (seek_sound _ _ _ _ _ he).2.1

theorem side_at_eventual (compare : ℚ → ℕ → Option Bool) (z : ℝ) (hd : DecidesAway compare z)
    (q : ℚ) (hq : (q:ℝ) ≠ z) : ∃ budget s, sideAt compare q budget = some s := by
  obtain ⟨n,s,hs⟩ := hd q hq
  obtain ⟨r,hr⟩ := seek_complete (compare q) (fun _ => true) n n s le_rfl hs rfl
  exact ⟨n,r.2,by simp [sideAt,hr]⟩

theorem side_at_persistent (compare : ℚ → ℕ → Option Bool) (q : ℚ) (n m : ℕ) (hn : n ≤ m)
    (s : Bool) (h : sideAt compare q n = some s) : sideAt compare q m = some s := by
  unfold sideAt at *
  cases he : seek (compare q) (fun _ => true) n with
  | none => simp [he] at h
  | some p =>
    simp [he] at h
    subst s
    simp [seek_persistent _ _ n m hn p he]

def bracketAt (compare : ℚ → ℕ → Option Bool) (b : Bounds) (budget : ℕ) : Option Bounds :=
  if sideAt compare b.lo budget = some true ∧ sideAt compare b.hi budget = some false then some b else none

theorem bracket_at_sound (compare : ℚ → ℕ → Option Bool) (z : ℝ) (hc : SoundCompare compare z)
    (b out : Bounds) (budget : ℕ) (h : bracketAt compare b budget = some out) : out = b ∧ out.encloses z := by
  unfold bracketAt at h
  split at h
  next he =>
    cases h
    exact ⟨rfl,side_at_sound compare z hc b.lo budget true he.1,side_at_sound compare z hc b.hi budget false he.2⟩
  next _ => contradiction

theorem bracket_at_eventual (compare : ℚ → ℕ → Option Bool) (z : ℝ) (hc : SoundCompare compare z)
    (hd : DecidesAway compare z) (b : Bounds) (hl : (b.lo:ℝ) < z) (hu : z < (b.hi:ℝ)) :
    ∃ budget, bracketAt compare b budget = some b := by
  obtain ⟨n,s,hs⟩ := side_at_eventual compare z hd b.lo hl.ne
  obtain ⟨m,t,ht⟩ := side_at_eventual compare z hd b.hi hu.ne'
  have he : s = true := by
    cases s
    · have h := side_at_sound compare z hc b.lo n false hs
      exact False.elim ((not_le_of_gt hl) h)
    · rfl
  have hf : t = false := by
    cases t
    · rfl
    · have h := side_at_sound compare z hc b.hi m true ht
      exact False.elim ((not_le_of_gt hu) h)
  subst s t
  exact ⟨max n m,by simp [bracketAt,side_at_persistent _ _ _ _ (le_max_left n m) _ hs,
    side_at_persistent _ _ _ _ (le_max_right n m) _ ht]⟩

/-- Fair search over bracket sizes and comparison budgets. Candidate
    intervals may be tailored to the domain (e.g. a half-line branch). -/
def bracketCandidate (compare : ℚ → ℕ → Option Bool) (grid : ℕ → Bounds) (code : ℕ) : Option Bounds :=
  bracketAt compare (grid (Nat.unpair code).1) (Nat.unpair code).2

def discover (compare : ℚ → ℕ → Option Bool) (grid : ℕ → Bounds) (fuel : ℕ) : Option Bounds :=
  (seek (bracketCandidate compare grid) (fun _ => true) fuel).map Prod.snd

theorem discover_sound (compare : ℚ → ℕ → Option Bool) (z : ℝ) (hc : SoundCompare compare z)
    (grid : ℕ → Bounds) (fuel : ℕ) (b : Bounds) (h : discover compare grid fuel = some b) : b.encloses z := by
  unfold discover at h
  cases he : seek (bracketCandidate compare grid) (fun _ => true) fuel with
  | none => simp [he] at h
  | some r =>
    simp [he] at h
    subst b
    exact (bracket_at_sound compare z hc _ _ _ (seek_sound _ _ _ _ _ he).2.1).2

theorem discover_eventual (compare : ℚ → ℕ → Option Bool) (z : ℝ) (hc : SoundCompare compare z)
    (hd : DecidesAway compare z) (grid : ℕ → Bounds)
    (hgrid : ∃ k, ((grid k).lo:ℝ) < z ∧ z < ((grid k).hi:ℝ)) :
    ∃ fuel b, discover compare grid fuel = some b := by
  obtain ⟨k,hl,hu⟩ := hgrid
  obtain ⟨n,hn⟩ := bracket_at_eventual compare z hc hd (grid k) hl hu
  have he : bracketCandidate compare grid (Nat.pair k n) = some (grid k) := by
    simpa [bracketCandidate,Nat.unpair_pair] using hn
  obtain ⟨r,hr⟩ := seek_complete (bracketCandidate compare grid) (fun _ => true)
    (Nat.pair k n) (Nat.pair k n) (grid k) le_rfl he rfl
  exact ⟨Nat.pair k n,r.2,by simp [discover,hr]⟩

theorem discover_persistent (compare : ℚ → ℕ → Option Bool) (grid : ℕ → Bounds)
    (n m : ℕ) (hn : n ≤ m) (b : Bounds) (h : discover compare grid n = some b) :
    discover compare grid m = some b := by
  unfold discover at *
  cases he : seek (bracketCandidate compare grid) (fun _ => true) n with
  | none => simp [he] at h
  | some r =>
    simp [he] at h
    subst b
    simp [seek_persistent _ _ n m hn r he]

def symmetricGrid (n : ℕ) : Bounds := ⟨-((n:ℚ)+1),(n:ℚ)+1⟩

theorem symmetric_grid_covers (z : ℝ) : ∃ n, ((symmetricGrid n).lo:ℝ) < z ∧ z < ((symmetricGrid n).hi:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt |z|
  refine ⟨n,?_⟩
  unfold symmetricGrid
  dsimp
  push_cast
  exact ⟨by linarith [neg_abs_le z],by linarith [le_abs_self z]⟩

def inverseAuto (compare : ℚ → ℕ → Option Bool) (grid : ℕ → Bounds) (tol : ℚ) (fuel : ℕ) : Option (ℕ × Bounds) := do
  let b ← discover compare grid fuel
  inverseAdaptive compare b tol fuel

theorem inverse_auto_sound (compare : ℚ → ℕ → Option Bool) (z : ℝ) (hc : SoundCompare compare z)
    (grid : ℕ → Bounds) (tol : ℚ) (fuel k : ℕ) (out : Bounds) (h : inverseAuto compare grid tol fuel = some (k,out)) :
    out.encloses z ∧ |(center out:ℝ)-z| ≤ (tol:ℝ)/2 := by
  obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
  exact inverse_adaptive_sound compare z hc b (discover_sound _ _ hc _ _ _ hb) tol fuel k out h

theorem inverse_auto_eventual (compare : ℚ → ℕ → Option Bool) (z : ℝ) (hc : SoundCompare compare z)
    (hd : DecidesAway compare z) (grid : ℕ → Bounds)
    (hgrid : ∃ k, ((grid k).lo:ℝ) < z ∧ z < ((grid k).hi:ℝ)) (tol : ℚ) (ht : 0 < tol) :
    ∃ fuel k out, inverseAuto compare grid tol fuel = some (k,out) := by
  obtain ⟨n,b,hb⟩ := discover_eventual compare z hc hd grid hgrid
  obtain ⟨m,k,out,hout⟩ := inverse_adaptive_eventual compare z hc hd b (discover_sound _ _ hc _ _ _ hb) tol ht
  refine ⟨max n m,k,out,?_⟩
  unfold inverseAuto
  rw [discover_persistent _ _ n _ (le_max_left _ _) _ hb]
  exact seek_persistent _ _ m _ (le_max_right _ _) _ hout

end AxiomADResearch.InverseBrackets
