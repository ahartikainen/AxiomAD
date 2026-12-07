module
public import GaussianAdaptive
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace AxiomADResearch.RationalQuadrature.Interval
abbrev encloses (b : Interval) (x : ℝ) : Prop := Encloses b x
end AxiomADResearch.RationalQuadrature.Interval

namespace AxiomADResearch.AdaptiveInverse
open Filter Set RationalQuadrature IntervalConvergence
open scoped Topology
set_option maxHeartbeats 1500000
abbrev Bounds := Interval

/- The finite-budget search and two-probe refinement below are the round-27
   reference algorithms ported to module-mode intervals, not a new numerical
   method. They are rechecked here so the convergent comparators can be
   composed with the actual executable search. -/
/-- Finite budget, no guessed convergence and no tolerance relaxation. Every
    accepted result carries its exact iteration index. -/
def seek {α : Type} (eval : ℕ → Option α) (accept : α → Bool) : ℕ → Option (ℕ × α)
  | 0 => (eval 0).bind fun a => if accept a then some (0,a) else none
  | n+1 => (seek eval accept n).orElse fun _ =>
      (eval (n+1)).bind fun a => if accept a then some (n+1,a) else none

theorem seek_sound {α : Type} (eval : ℕ → Option α) (accept : α → Bool)
    (budget n : ℕ) (a : α) (h : seek eval accept budget = some (n,a)) :
    n ≤ budget ∧ eval n = some a ∧ accept a = true := by
  induction budget with
  | zero =>
    simp only [seek, Option.bind_eq_some_iff] at h
    obtain ⟨v,hv,h⟩ := h
    split at h
    next ha =>
      cases h
      exact ⟨le_rfl,hv,ha⟩
    next _ => contradiction
  | succ k ih =>
    simp only [seek] at h
    cases he : seek eval accept k with
    | some v =>
      rw [he] at h
      simp at h
      subst v
      obtain ⟨hn,hv,ha⟩ := ih he
      exact ⟨hn.trans (Nat.le_succ k),hv,ha⟩
    | none =>
      rw [he] at h
      simp only [Option.orElse_none, Option.bind_eq_some_iff] at h
      obtain ⟨v,hv,h⟩ := h
      split at h
      next ha =>
        cases h
        exact ⟨le_rfl,hv,ha⟩
      next _ => contradiction

theorem seek_complete {α : Type} (eval : ℕ → Option α) (accept : α → Bool)
    (budget n : ℕ) (a : α) (hn : n ≤ budget) (hv : eval n = some a) (ha : accept a = true) :
    ∃ r, seek eval accept budget = some r := by
  induction budget with
  | zero =>
    have he : n = 0 := by omega
    subst n
    exact ⟨(0,a),by simp [seek,hv,ha]⟩
  | succ k ih =>
    by_cases h : n ≤ k
    · obtain ⟨r,hr⟩ := ih h
      exact ⟨r,by simp [seek,hr]⟩
    · have he : n = k+1 := by omega
      subst n
      cases hs : seek eval accept k with
      | none => exact ⟨(k+1,a),by simp [seek,hs,hv,ha]⟩
      | some r => exact ⟨r,by simp [seek,hs]⟩

theorem seek_persistent {α : Type} (eval : ℕ → Option α) (accept : α → Bool)
    (n m : ℕ) (h : n ≤ m) (r : ℕ × α) (hr : seek eval accept n = some r) :
    seek eval accept m = some r := by
  induction m with
  | zero => simpa [show n = 0 by omega] using hr
  | succ k ih =>
    by_cases hn : n ≤ k
    · simp [seek,ih hn]
    · have he : n = k+1 := by omega
      simpa only [he] using hr

def narrow (tol : ℚ) (b : Bounds) : Bool := decide (0 ≤ width b ∧ width b ≤ tol)

def center (b : Bounds) : ℚ := (b.lo+b.hi)/2

theorem narrow_sound (tol : ℚ) (b : Bounds) (x : ℝ) (h : b.encloses x)
    (hn : narrow tol b = true) : |(center b:ℝ)-x| ≤ (tol:ℝ)/2 := by
  have hw : width b ≤ tol := (of_decide_eq_true hn).2
  unfold width at hw
  have hw' : (b.hi:ℝ)-b.lo ≤ tol := by exact_mod_cast hw
  unfold center
  push_cast
  exact abs_le.mpr ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩

theorem adaptive_sound (eval : ℕ → Option Bounds) (x : ℝ) (tol : ℚ)
    (sound : ∀ n b, eval n = some b → b.encloses x) (budget n : ℕ) (b : Bounds)
    (h : seek eval (narrow tol) budget = some (n,b)) :
    b.encloses x ∧ |(center b:ℝ)-x| ≤ (tol:ℝ)/2 := by
  obtain ⟨_,he,ha⟩ := seek_sound _ _ _ _ _ h
  exact ⟨sound _ _ he,narrow_sound _ _ _ (sound _ _ he) ha⟩

theorem adaptive_complete (eval : ℕ → Option Bounds) (x : ℝ) (tol : ℚ)
    (sound : ∀ n b, eval n = some b → b.encloses x)
    (converges : ∀ e : ℚ, 0 < e → ∃ n b, eval n = some b ∧ width b ≤ e)
    (ht : 0 < tol) : ∃ budget n b, seek eval (narrow tol) budget = some (n,b) := by
  obtain ⟨n,b,hb,hw⟩ := converges tol ht
  have ha : narrow tol b = true := by
    unfold narrow
    exact decide_eq_true ⟨width_nonneg _ _ (sound n b hb),hw⟩
  obtain ⟨⟨k,c⟩,hc⟩ := seek_complete eval (narrow tol) n n b le_rfl hb ha
  exact ⟨n,k,c,hc⟩

/-- True certifies q <= root; false certifies root <= q. A comparison may
    return none, including at the exact root. No false decision is allowed. -/
def SoundCompare (compare : ℚ → ℕ → Option Bool) (z : ℝ) : Prop :=
  ∀ q n s, compare q n = some s → (if s then (q:ℝ) ≤ z else z ≤ (q:ℝ))

def DecidesAway (compare : ℚ → ℕ → Option Bool) (z : ℝ) : Prop :=
  ∀ q : ℚ, (q:ℝ) ≠ z → ∃ n s, compare q n = some s

def firstPoint (b : Bounds) : ℚ := b.lo+width b/3
def secondPoint (b : Bounds) : ℚ := b.hi-width b/3

def cut (b : Bounds) (q : ℚ) (s : Bool) : Bounds :=
  if s then ⟨q,b.hi⟩ else ⟨b.lo,q⟩

theorem cut_sound (b : Bounds) (q : ℚ) (s : Bool) (z : ℝ) (hb : b.encloses z)
    (hs : if s then (q:ℝ) ≤ z else z ≤ (q:ℝ)) : (cut b q s).encloses z := by
  cases s
  · exact ⟨hb.1,hs⟩
  · exact ⟨hs,hb.2⟩

theorem cut_width (b : Bounds) (q : ℚ) (s : Bool)
    (hq : firstPoint b ≤ q ∧ q ≤ secondPoint b) : width (cut b q s) ≤ (2/3:ℚ)*width b := by
  cases s <;> simp only [cut,Bool.false_eq_true,ite_false,ite_true,width,firstPoint,secondPoint] at * <;> linarith

theorem first_point_between (b : Bounds) (h : 0 ≤ width b) :
    firstPoint b ≤ firstPoint b ∧ firstPoint b ≤ secondPoint b := by
  unfold firstPoint secondPoint width at *
  exact ⟨le_rfl,by linarith⟩

theorem second_point_between (b : Bounds) (h : 0 ≤ width b) :
    firstPoint b ≤ secondPoint b ∧ secondPoint b ≤ secondPoint b :=
  ⟨(first_point_between b h).2,le_rfl⟩

theorem distinct_points (b : Bounds) (h : 0 < width b) : firstPoint b < secondPoint b := by
  unfold firstPoint secondPoint width at *
  linarith

/-- Two distinct rational probes prevent a stalled equality comparison.
    Either certified side removes at least one third of the interval. -/
def triCandidate (compare : ℚ → ℕ → Option Bool) (n : ℕ) (b : Bounds) : Option Bounds :=
  if b.lo = b.hi then some b else
    ((compare (firstPoint b) n).map (cut b (firstPoint b))).orElse fun _ =>
      (compare (secondPoint b) n).map (cut b (secondPoint b))

theorem tri_candidate_sound (compare : ℚ → ℕ → Option Bool) (z : ℝ)
    (hc : SoundCompare compare z) (n : ℕ) (b c : Bounds) (hb : b.encloses z)
    (h : triCandidate compare n b = some c) : c.encloses z ∧ width c ≤ (2/3:ℚ)*width b := by
  unfold triCandidate at h
  split at h
  next he =>
    cases h
    exact ⟨hb,by simp [width,he]⟩
  next _ =>
    have hw := width_nonneg b z hb
    cases h1 : compare (firstPoint b) n with
    | some s =>
      simp [h1] at h
      subst c
      exact ⟨cut_sound _ _ _ _ hb (hc _ _ _ h1),cut_width _ _ _ (first_point_between _ hw)⟩
    | none =>
      cases h2 : compare (secondPoint b) n with
      | none => simp [h1,h2] at h
      | some s =>
        simp [h1,h2] at h
        subst c
        exact ⟨cut_sound _ _ _ _ hb (hc _ _ _ h2),cut_width _ _ _ (second_point_between _ hw)⟩

theorem tri_candidate_eventual (compare : ℚ → ℕ → Option Bool) (z : ℝ)
    (hd : DecidesAway compare z) (b : Bounds) (hb : b.encloses z) :
    ∃ n c, triCandidate compare n b = some c := by
  by_cases he : b.lo = b.hi
  · exact ⟨0,b,by simp [triCandidate,he]⟩
  have hw : 0 < width b := by
    have h := width_nonneg b z hb
    unfold width at *
    exact lt_of_le_of_ne h (by intro h0; apply he; linarith)
  by_cases hq : (firstPoint b:ℝ) = z
  · have hlt : (firstPoint b:ℝ) < secondPoint b := by exact_mod_cast distinct_points b hw
    obtain ⟨n,s,hs⟩ := hd (secondPoint b) (by linarith)
    cases h1 : compare (firstPoint b) n with
    | none => exact ⟨n,cut b (secondPoint b) s,by simp [triCandidate,he,h1,hs]⟩
    | some r => exact ⟨n,cut b (firstPoint b) r,by simp [triCandidate,he,h1]⟩
  · obtain ⟨n,s,hs⟩ := hd (firstPoint b) hq
    exact ⟨n,cut b (firstPoint b) s,by simp [triCandidate,he,hs]⟩

def triSearch (compare : ℚ → ℕ → Option Bool) (budget : ℕ) (b : Bounds) : Option Bounds :=
  (seek (fun n => triCandidate compare n b) (fun _ => true) budget).map Prod.snd

theorem tri_search_sound (compare : ℚ → ℕ → Option Bool) (z : ℝ)
    (hc : SoundCompare compare z) (budget : ℕ) (b c : Bounds) (hb : b.encloses z)
    (h : triSearch compare budget b = some c) : c.encloses z ∧ width c ≤ (2/3:ℚ)*width b := by
  unfold triSearch at h
  cases he : seek (fun n => triCandidate compare n b) (fun _ => true) budget with
  | none => simp [he] at h
  | some p =>
    simp [he] at h
    subst c
    exact tri_candidate_sound _ _ hc _ _ _ hb (seek_sound _ _ _ _ _ he).2.1

theorem tri_search_eventual (compare : ℚ → ℕ → Option Bool) (z : ℝ)
    (hd : DecidesAway compare z) (b : Bounds) (hb : b.encloses z) :
    ∃ budget c, triSearch compare budget b = some c := by
  obtain ⟨n,c,hc⟩ := tri_candidate_eventual compare z hd b hb
  obtain ⟨p,hp⟩ := seek_complete (fun n => triCandidate compare n b) (fun _ => true) n n c le_rfl hc rfl
  exact ⟨n,p.2,by simp [triSearch,hp]⟩

theorem tri_search_persistent (compare : ℚ → ℕ → Option Bool) (n m : ℕ) (hn : n ≤ m)
    (b c : Bounds) (h : triSearch compare n b = some c) : triSearch compare m b = some c := by
  unfold triSearch at *
  cases he : seek (fun n => triCandidate compare n b) (fun _ => true) n with
  | none => simp [he] at h
  | some p =>
    simp [he] at h
    subst c
    simp [seek_persistent _ _ n m hn p he]

def triRefine (compare : ℚ → ℕ → Option Bool) (budget : ℕ) : ℕ → Bounds → Option Bounds
  | 0,b => some b
  | n+1,b => (triSearch compare budget b).bind (triRefine compare budget n)

theorem tri_refine_sound (compare : ℚ → ℕ → Option Bool) (z : ℝ) (hc : SoundCompare compare z)
    (budget n : ℕ) (b c : Bounds) (hb : b.encloses z) (h : triRefine compare budget n b = some c) :
    c.encloses z ∧ width c ≤ (2/3:ℚ)^n*width b := by
  induction n generalizing b c with
  | zero =>
    simp [triRefine] at h
    subst c
    exact ⟨hb,by simp⟩
  | succ n ih =>
    simp only [triRefine,Option.bind_eq_some_iff] at h
    obtain ⟨d,hd,h⟩ := h
    obtain ⟨hde,hdw⟩ := tri_search_sound _ _ hc _ _ _ hb hd
    obtain ⟨he,hw⟩ := ih _ _ hde h
    refine ⟨he,hw.trans ?_⟩
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left hdw (by positivity)

theorem tri_refine_persistent (compare : ℚ → ℕ → Option Bool) (n m : ℕ) (hm : n ≤ m)
    (steps : ℕ) (b c : Bounds) (h : triRefine compare n steps b = some c) :
    triRefine compare m steps b = some c := by
  induction steps generalizing b c with
  | zero => exact h
  | succ steps ih =>
    simp only [triRefine,Option.bind_eq_some_iff] at h ⊢
    obtain ⟨d,hd,h⟩ := h
    exact ⟨d,tri_search_persistent compare n m hm b d hd,ih _ _ h⟩

theorem tri_refine_eventual (compare : ℚ → ℕ → Option Bool) (z : ℝ)
    (hc : SoundCompare compare z) (hd : DecidesAway compare z)
    (steps : ℕ) (b : Bounds) (hb : b.encloses z) :
    ∃ budget c, triRefine compare budget steps b = some c := by
  induction steps generalizing b with
  | zero => exact ⟨0,b,rfl⟩
  | succ steps ih =>
    obtain ⟨n,d,hn⟩ := tri_search_eventual compare z hd b hb
    have he := (tri_search_sound compare z hc n b d hb hn).1
    obtain ⟨m,c,hm⟩ := ih d he
    refine ⟨max n m,c,?_⟩
    simp only [triRefine,Option.bind_eq_some_iff]
    exact ⟨d,tri_search_persistent _ _ _ (le_max_left _ _) _ _ hn,
      tri_refine_persistent _ _ _ (le_max_right _ _) _ _ _ hm⟩

/-- Fair enumeration of precision and refinement budgets, not a diagonal
    search which could fail forever if it demands too many steps at once. -/
def inverseCandidate (compare : ℚ → ℕ → Option Bool) (b : Bounds) (code : ℕ) : Option Bounds :=
  triRefine compare (Nat.unpair code).1 (Nat.unpair code).2 b

def inverseAdaptive (compare : ℚ → ℕ → Option Bool) (b : Bounds) (tol : ℚ) (fuel : ℕ) : Option (ℕ × Bounds) :=
  seek (inverseCandidate compare b) (narrow tol) fuel

theorem inverse_adaptive_sound (compare : ℚ → ℕ → Option Bool) (z : ℝ)
    (hc : SoundCompare compare z) (b : Bounds) (hb : b.encloses z) (tol : ℚ) (fuel k : ℕ) (out : Bounds)
    (h : inverseAdaptive compare b tol fuel = some (k,out)) :
    out.encloses z ∧ |(center out:ℝ)-z| ≤ (tol:ℝ)/2 := by
  apply adaptive_sound (inverseCandidate compare b) z tol _ fuel k out h
  intro n c hn
  exact (tri_refine_sound compare z hc _ _ b c hb hn).1

theorem inverse_adaptive_eventual (compare : ℚ → ℕ → Option Bool) (z : ℝ)
    (hc : SoundCompare compare z) (hd : DecidesAway compare z)
    (b : Bounds) (hb : b.encloses z) (tol : ℚ) (ht : 0 < tol) :
    ∃ fuel k c, inverseAdaptive compare b tol fuel = some (k,c) := by
  apply adaptive_complete (inverseCandidate compare b) z tol _ _ ht
  · intro n c hn
    exact (tri_refine_sound compare z hc _ _ b c hb hn).1
  · intro e he
    have hp : Tendsto (fun n : ℕ => (2/3:ℚ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hh : Tendsto (fun n : ℕ => (2/3:ℚ)^n*width b) atTop (𝓝 0) := by
      simpa only [zero_mul] using hp.mul_const (width b)
    obtain ⟨steps,hs⟩ := (hh.eventually (Iio_mem_nhds he)).exists
    obtain ⟨budget,c,hc'⟩ := tri_refine_eventual compare z hc hd steps b hb
    refine ⟨Nat.pair budget steps,c,by simpa [inverseCandidate,Nat.unpair_pair] using hc',?_⟩
    exact (tri_refine_sound compare z hc budget steps b c hb hc').2.trans hs.le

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


open GaussianAdaptive

def normalAuto (p tol : ℚ) (fuel : ℕ) : Option (ℕ × Interval) :=
  if 0 < p ∧ p < 1 then inverseAuto (normalCompare p) symmetricGrid tol fuel else none

def erfcAuto (p tol : ℚ) (fuel : ℕ) : Option (ℕ × Interval) :=
  if 0 < p ∧ p < 2 then inverseAuto (erfcCompare p) symmetricGrid tol fuel else none

theorem normal_auto_sound (p tol : ℚ) (fuel k : ℕ) (b : Interval) (z : ℝ) (hz : cdf (1/2) z = p)
    (h : normalAuto p tol fuel = some (k,b)) : Encloses b z ∧ |(center b:ℝ)-z| ≤ (tol:ℝ)/2 := by
  unfold normalAuto at h
  split at h
  next _ => exact inverse_auto_sound _ z (fun q n s hs => normal_compare_sound p q n z hz s hs) _ _ _ _ _ h
  next _ => contradiction

theorem erfc_auto_sound (p tol : ℚ) (fuel k : ℕ) (b : Interval) (z : ℝ) (hz : erfc z = p)
    (h : erfcAuto p tol fuel = some (k,b)) : Encloses b z ∧ |(center b:ℝ)-z| ≤ (tol:ℝ)/2 := by
  unfold erfcAuto at h
  split at h
  next _ => exact inverse_auto_sound _ z (fun q n s hs => erfc_compare_sound p q n z hz s hs) _ _ _ _ _ h
  next _ => contradiction

theorem normal_auto_eventual (p tol : ℚ) (hp : 0 < p) (h1 : p < 1) (ht : 0 < tol) :
    ∃ fuel k b, normalAuto p tol fuel = some (k,b) := by
  obtain ⟨z,hz,_⟩ := quantile_exists_unique (1/2) p (by norm_num) (by exact_mod_cast hp) (by exact_mod_cast h1)
  have hs : SoundCompare (normalCompare p) z := fun q n s h => normal_compare_sound p q n z hz s h
  have hd : DecidesAway (normalCompare p) z := fun q hq => (normal_compare_eventual p q z hz hq).exists
  obtain ⟨fuel,k,b,hb⟩ := inverse_auto_eventual _ z hs hd _ (symmetric_grid_covers z) tol ht
  exact ⟨fuel,k,b,by simp [normalAuto,hp,h1,hb]⟩

theorem erfc_auto_eventual (p tol : ℚ) (hp : 0 < p) (h2 : p < 2) (ht : 0 < tol) :
    ∃ fuel k b, erfcAuto p tol fuel = some (k,b) := by
  obtain ⟨z,hz,_⟩ := erfc_exists_unique p (by exact_mod_cast hp) (by exact_mod_cast h2)
  have hs : SoundCompare (erfcCompare p) z := fun q n s h => erfc_compare_sound p q n z hz s h
  have hd : DecidesAway (erfcCompare p) z := fun q hq => (erfc_compare_eventual p q z hz hq).exists
  obtain ⟨fuel,k,b,hb⟩ := inverse_auto_eventual _ z hs hd _ (symmetric_grid_covers z) tol ht
  exact ⟨fuel,k,b,by simp [erfcAuto,hp,h2,hb]⟩

end AxiomADResearch.AdaptiveInverse
