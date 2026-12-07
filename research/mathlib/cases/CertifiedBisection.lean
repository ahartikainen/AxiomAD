import ElementaryRangeCertificates
import NormalQuantileExistence

namespace AxiomADResearch.CertifiedBisection
open BinaryRangeReduction ElementaryRangeCertificates NormalDistributionCertificates
open NormalQuantileExistence InverseNormalCertificate

/-- True means the midpoint is at or below the root. None is uncertainty,
not a comparison result. Every call consumes a finite iteration budget. -/
def bisect (compare : ℚ → Option Bool) : ℕ → Bounds → Option Bounds
  | 0, b => some b
  | n+1, b => do
    let m := (b.lo+b.hi)/2
    let side ← compare m
    bisect compare n (if side then ⟨m,b.hi⟩ else ⟨b.lo,m⟩)

def width (b : Bounds) : ℚ := b.hi-b.lo

theorem bisect_sound (compare : ℚ → Option Bool) (z : ℝ)
    (hc : ∀ q : ℚ, ∀ side : Bool, compare q = some side →
      (if side then (q:ℝ) ≤ z else z ≤ (q:ℝ)))
    (n : ℕ) (b out : Bounds) (hb : b.encloses z)
    (h : bisect compare n b = some out) :
    out.encloses z ∧ width out = width b / 2^n := by
  induction n generalizing b out with
  | zero =>
    simp [bisect] at h
    subst out
    exact ⟨hb,by simp⟩
  | succ n ih =>
    simp only [bisect] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨side,hs,h⟩
    have he := hc _ side hs
    cases side
    · simp only [Bool.false_eq_true,ite_false] at h he
      have hm : (⟨b.lo,(b.lo+b.hi)/2⟩ : Bounds).encloses z := ⟨hb.1,he⟩
      obtain ⟨ho,hw⟩ := ih _ _ hm h
      refine ⟨ho,?_⟩
      rw [hw,pow_succ]
      unfold width
      ring
    · simp only [ite_true] at h he
      have hm : (⟨(b.lo+b.hi)/2,b.hi⟩ : Bounds).encloses z := ⟨he,hb.2⟩
      obtain ⟨ho,hw⟩ := ih _ _ hm h
      refine ⟨ho,?_⟩
      rw [hw,pow_succ]
      unfold width
      ring

theorem bisect_total (compare : ℚ → Option Bool) (hc : ∀ q, ∃ s, compare q = some s)
    (n : ℕ) (b : Bounds) : ∃ out, bisect compare n b = some out := by
  induction n generalizing b with
  | zero => exact ⟨b,rfl⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := hc ((b.lo+b.hi)/2)
    obtain ⟨out,ho⟩ := ih (if s then ⟨(b.lo+b.hi)/2,b.hi⟩ else ⟨b.lo,(b.lo+b.hi)/2⟩)
    exact ⟨out,by simp [bisect,hs,ho]⟩

/-- Exact rational square comparisons, with a nonnegative midpoint guard. -/
def sqrtCompare (x q : ℚ) : Option Bool :=
  if q < 0 then some true else some (decide (q^2 ≤ x))

theorem sqrt_compare_sound (x q : ℚ) (hx : 0 ≤ x) (s : Bool)
    (h : sqrtCompare x q = some s) :
    if s then (q:ℝ) ≤ Real.sqrt (x:ℝ) else Real.sqrt (x:ℝ) ≤ (q:ℝ) := by
  unfold sqrtCompare at h
  split at h
  next hq =>
    simp only [Option.some.injEq] at h
    subst s
    simp only [ite_true]
    exact (show (q:ℝ) ≤ 0 from by exact_mod_cast hq.le).trans (Real.sqrt_nonneg _)
  next hq =>
    have hq' : 0 ≤ (q:ℝ) := by exact_mod_cast le_of_not_gt hq
    have hx' : 0 ≤ (x:ℝ) := by exact_mod_cast hx
    have hs := Real.sq_sqrt hx'
    have hn := Real.sqrt_nonneg (x:ℝ)
    by_cases hle : q^2 ≤ x
    · simp [hle] at h
      subst s
      simp only [ite_true]
      have hr : (q:ℝ)^2 ≤ (x:ℝ) := by exact_mod_cast hle
      nlinarith
    · simp [hle] at h
      subst s
      simp only [Bool.false_eq_true,ite_false]
      have hr : (x:ℝ) < (q:ℝ)^2 := by exact_mod_cast lt_of_not_ge hle
      nlinarith

def sqrtAuto (x : ℚ) (n : ℕ) : Option Bounds :=
  if 0 ≤ x then bisect (sqrtCompare x) n ⟨0,max 1 x⟩ else none

theorem sqrt_initial (x : ℚ) (hx : 0 ≤ x) :
    (⟨0,max 1 x⟩ : Bounds).encloses (Real.sqrt (x:ℝ)) := by
  apply (sqrt_bracket_sound x 0 (max 1 x) ?_).2
  simp only [sqrtBracket,decide_eq_true_eq]
  refine ⟨hx,le_rfl, (by positivity), (by simpa using hx),?_⟩
  by_cases h : x ≤ 1
  · simpa [max_eq_left h] using h
  · rw [max_eq_right (le_of_not_ge h)]
    nlinarith

theorem sqrt_auto_sound (x : ℚ) (n : ℕ) (out : Bounds) (h : sqrtAuto x n = some out) :
    0 ≤ x ∧ out.encloses (Real.sqrt (x:ℝ)) ∧ width out = max 1 x / 2^n := by
  unfold sqrtAuto at h
  split at h
  next hx =>
    obtain ⟨he,hw⟩ := bisect_sound _ _ (fun q s hq => sqrt_compare_sound x q hx s hq)
      n _ out (sqrt_initial x hx) h
    exact ⟨hx,he,by simpa [width] using hw⟩
  next _ => contradiction

theorem sqrt_auto_total (x : ℚ) (hx : 0 ≤ x) (n : ℕ) : ∃ out, sqrtAuto x n = some out := by
  unfold sqrtAuto
  rw [ite_eq_left hx]
  apply bisect_total
  intro q
  by_cases h : q < 0 <;> simp [sqrtCompare,h]

/-- Certified comparison for a normal quantile. Overlapping probability
intervals are rejected, not assigned an arbitrary side. -/
def normalCompare (p h : ℚ) (n precision order : ℕ) (q : ℚ) : Option Bool := do
  let b ← normalCdfFull q h n precision order
  if b.hi ≤ p then some true else if p ≤ b.lo then some false else none

theorem normal_compare_sound (p h : ℚ) (n precision order : ℕ) (q : ℚ) (side : Bool)
    (hp : 0 < p) (h1 : p < 1)
    (hc : normalCompare p h n precision order q = some side) :
    if side then (q:ℝ) ≤ normalQuantile p else normalQuantile p ≤ (q:ℝ) := by
  unfold normalCompare at hc
  rcases Option.bind_eq_some_iff.mp hc with ⟨b,hb,hc⟩
  have he := normal_cdf_full_sound _ _ _ _ _ _ hb
  have hz := normal_quantile_spec (p:ℝ) (by exact_mod_cast hp) (by exact_mod_cast h1)
  split at hc
  next hh =>
    simp only [Option.some.injEq] at hc
    subst side
    simp only [ite_true]
    apply normal_cdf_strict_mono.le_iff_le.mp
    rw [hz]
    exact he.2.trans (by exact_mod_cast hh)
  next _ =>
    split at hc
    next hh =>
      simp only [Option.some.injEq] at hc
      subst side
      simp only [Bool.false_eq_true,ite_false]
      apply normal_cdf_strict_mono.le_iff_le.mp
      rw [hz]
      exact (show (p:ℝ) ≤ b.lo from by exact_mod_cast hh).trans he.1
    next _ => contradiction

def normalRefine (p lo hi h : ℚ) (n precision order steps : ℕ) : Option Bounds := do
  let b ← quantileBracket p lo hi h n precision order
  bisect (normalCompare p h n precision order) steps b

theorem normal_refine_sound (p lo hi h : ℚ) (n precision order steps : ℕ) (out : Bounds)
    (hc : normalRefine p lo hi h n precision order steps = some out) :
    out.encloses (normalQuantile p) ∧ width out = (hi-lo)/2^steps := by
  unfold normalRefine at hc
  rcases Option.bind_eq_some_iff.mp hc with ⟨b,hb,hc⟩
  obtain ⟨hp,h1,_⟩ := quantile_bracket_sound _ _ _ _ _ _ _ _ hb
  have he := quantile_bracket_encloses_quantile _ _ _ _ _ _ _ _ hb
  obtain ⟨hv,hw⟩ := bisect_sound _ _ (fun q s hh => normal_compare_sound p h n precision order q s hp h1 hh) steps b out he hc
  have hbe : b = ⟨lo,hi⟩ := by
    unfold quantileBracket at hb
    split at hb
    · rcases Option.bind_eq_some_iff.mp hb with ⟨a,_,hb⟩
      rcases Option.bind_eq_some_iff.mp hb with ⟨d,_,hb⟩
      split at hb
      · exact (Option.some.inj hb).symm
      · contradiction
    · contradiction
  exact ⟨hv,by simpa [hbe,width] using hw⟩

end AxiomADResearch.CertifiedBisection
