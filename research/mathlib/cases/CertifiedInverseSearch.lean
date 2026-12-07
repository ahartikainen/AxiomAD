import AdaptiveCertificates
import Mathlib.Data.Nat.Pairing

namespace AxiomADResearch.CertifiedInverseSearch
open BinaryRangeReduction CertifiedBisection AdaptiveCertificates
open Filter Set
open scoped Topology
set_option maxHeartbeats 1500000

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

end AxiomADResearch.CertifiedInverseSearch
