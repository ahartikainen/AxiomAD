import LambertWReference

namespace AxiomADResearch.LambertWCertificates
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open ScalarJetAlgebra ScalarJetPrimitives FixedIntegerPowerJets
open AdaptiveCertificates ConvergentExponential CertifiedInverseSearch InverseBrackets LambertWReference
open Filter Set Real
open scoped Topology
set_option maxHeartbeats 1500000

def forwardBounds (q : ℚ) (n : ℕ) : Bounds := scale (expScaled q n) q

theorem forward_bounds_sound (q : ℚ) (n : ℕ) : (forwardBounds q n).encloses (forward q) :=
  scale_sound _ _ _ (exp_scaled_sound q n)

theorem forward_bounds_converges (q : ℚ) : ConvergesTo (forwardBounds q) (forward q) := by
  have h := exp_scaled_converges q
  refine ⟨forward_bounds_sound q,?_,?_⟩
  · by_cases hq : 0 ≤ q
    · simpa [forwardBounds,scale,hq,forward] using h.lo_limit.const_mul (q:ℝ)
    · simpa [forwardBounds,scale,hq,forward] using h.hi_limit.const_mul (q:ℝ)
  · by_cases hq : 0 ≤ q
    · simpa [forwardBounds,scale,hq,forward] using h.hi_limit.const_mul (q:ℝ)
    · simpa [forwardBounds,scale,hq,forward] using h.lo_limit.const_mul (q:ℝ)

/-- Outside a chosen branch the sign of the comparison is already known.
    On the decreasing branch, reverse the certified comparison. -/
def WCompare (lower : Bool) (p q : ℚ) (n : ℕ) : Option Bool :=
  if lower then
    if -1 ≤ q then some false else (compareBounds (forwardBounds q n) p).map Bool.not
  else if q ≤ -1 then some true else compareBounds (forwardBounds q n) p

theorem W_compare_sound (lower : Bool) (p : ℚ) (hp : valid lower (p:ℝ)) :
    SoundCompare (WCompare lower p) (W lower p) := by
  intro q n s h
  have hw := W_spec lower p hp
  cases lower
  · unfold WCompare at h
    simp only [Bool.false_eq_true,ite_false] at h
    split at h
    next hq =>
      cases h
      exact (show (q:ℝ) ≤ -1 by exact_mod_cast hq).trans (show -1 ≤ W false p from hw.1)
    next hq =>
      have hqr : (q:ℝ) ∈ Ici (-1:ℝ) := by
        change -1 ≤ (q:ℝ)
        exact_mod_cast (lt_of_not_ge hq).le
      have he := compare_bounds_sound _ p _ (forward_bounds_sound q n) s h
      have hm := forward_increasing.lt_iff_lt hqr (show W false p ∈ Ici (-1:ℝ) from hw.1)
      rw [hw.2] at hm
      cases s
      · exact (forward_increasing.lt_iff_lt (show W false p ∈ Ici (-1:ℝ) from hw.1) hqr |>.mp (by rwa [hw.2])).le
      · exact (hm.mp he).le
  · unfold WCompare at h
    simp only [ite_true] at h
    split at h
    next hq =>
      cases h
      exact (show W true p ≤ -1 from hw.1).trans (show (-1:ℝ) ≤ q by exact_mod_cast hq)
    next hq =>
      have hqr : (q:ℝ) ∈ Iic (-1:ℝ) := by
        change (q:ℝ) ≤ -1
        exact_mod_cast (lt_of_not_ge hq).le
      cases he : compareBounds (forwardBounds q n) p with
      | none => simp [he] at h
      | some t =>
        simp [he] at h
        have hst : s = !t := by rw [h]; simp
        subst s
        have hs := compare_bounds_sound _ p _ (forward_bounds_sound q n) t he
        have hqw : (q:ℝ) ∈ branchSet true := hqr
        have hm := (branch_mono true).lt_iff_lt hqw hw.1
        have hm' := (branch_mono true).lt_iff_lt hw.1 hqw
        simp only [Function.comp_apply,signed,ite_true,hw.2] at hm hm'
        cases t
        · exact (hm.mp (neg_lt_neg hs)).le
        · exact (hm'.mp (neg_lt_neg hs)).le

theorem W_compare_eventual (lower : Bool) (p : ℚ) (hp : valid lower (p:ℝ)) :
    DecidesAway (WCompare lower p) (W lower p) := by
  intro q hq
  have hw := W_spec lower p hp
  cases lower
  · by_cases h : q ≤ -1
    · exact ⟨0,true,by simp [WCompare,h]⟩
    · have hqr : (q:ℝ) ∈ branchSet false := by change -1 ≤ (q:ℝ); exact_mod_cast (lt_of_not_ge h).le
      have hn : forward (q:ℝ) ≠ p := by
        intro he
        exact hq (branch_unique false _ _ hqr hw.1 (he.trans hw.2.symm))
      obtain ⟨n,t,ht⟩ := (compare_bounds_eventual _ _ (forward_bounds_converges q) p hn).exists
      exact ⟨n,t,by simp [WCompare,h,ht]⟩
  · by_cases h : -1 ≤ q
    · exact ⟨0,false,by simp [WCompare,h]⟩
    · have hqr : (q:ℝ) ∈ branchSet true := by change (q:ℝ) ≤ -1; exact_mod_cast (lt_of_not_ge h).le
      have hn : forward (q:ℝ) ≠ p := by
        intro he
        exact hq (branch_unique true _ _ hqr hw.1 (he.trans hw.2.symm))
      obtain ⟨n,t,ht⟩ := (compare_bounds_eventual _ _ (forward_bounds_converges q) p hn).exists
      exact ⟨n,!t,by simp [WCompare,h,ht]⟩

/-- The domain admission is independent of the inverse solver and rejects
    unresolved branch-point comparisons instead of returning a junk value. -/
def validCheck (lower : Bool) (p : ℚ) (fuel : ℕ) : Bool :=
  (compareBounds (forwardBounds (-1) fuel) p == some true) && (!lower || decide (p < 0))

theorem valid_check_sound (lower : Bool) (p : ℚ) (fuel : ℕ) (h : validCheck lower p fuel = true) :
    valid lower (p:ℝ) := by
  have hh : compareBounds (forwardBounds (-1) fuel) p = some true ∧ (lower = true → p < 0) := by
    cases lower <;> simpa [validCheck] using h
  refine ⟨?_,fun he => ?_⟩
  · simpa using compare_bounds_sound _ p _ (forward_bounds_sound (-1) fuel) true hh.1
  · exact_mod_cast hh.2 he

theorem valid_check_eventual (lower : Bool) (p : ℚ) (hp : valid lower (p:ℝ)) :
    ∀ᶠ n in atTop, validCheck lower p n = true := by
  have h := compare_bounds_eventual _ _ (forward_bounds_converges (-1)) p (by simpa using hp.1.ne)
  filter_upwards [h] with n hn
  obtain ⟨s,hs⟩ := hn
  have he : s = true := by
    cases s
    · have hh := compare_bounds_sound _ p _ (forward_bounds_sound (-1) n) false hs
      exact False.elim (lt_asymm hp.1 (by simpa using hh))
    · rfl
  subst s
  cases lower
  · simp [validCheck,hs]
  · have hh : p < 0 := by exact_mod_cast hp.2 rfl
    simp [validCheck,hs,hh]

def WAuto (lower : Bool) (p tol : ℚ) (fuel : ℕ) : Option (ℕ × Bounds) :=
  if validCheck lower p fuel then inverseAuto (WCompare lower p) symmetricGrid tol fuel else none

theorem W_auto_sound (lower : Bool) (p tol : ℚ) (fuel k : ℕ) (b : Bounds)
    (h : WAuto lower p tol fuel = some (k,b)) :
    valid lower (p:ℝ) ∧ b.encloses (W lower p) ∧ |(center b:ℝ)-W lower p| ≤ (tol:ℝ)/2 := by
  unfold WAuto at h
  split at h
  next hc =>
    have hp := valid_check_sound lower p fuel hc
    exact ⟨hp,inverse_auto_sound _ _ (W_compare_sound lower p hp) _ _ _ _ _ h⟩
  next _ => contradiction

theorem W_auto_eventual (lower : Bool) (p tol : ℚ) (hp : valid lower (p:ℝ)) (ht : 0 < tol) :
    ∃ fuel k b, WAuto lower p tol fuel = some (k,b) := by
  let cmp := WCompare lower p
  let z := W lower p
  have hc : SoundCompare cmp z := W_compare_sound lower p hp
  have hd : DecidesAway cmp z := W_compare_eventual lower p hp
  obtain ⟨n,b,hb⟩ := discover_eventual cmp z hc hd symmetricGrid (symmetric_grid_covers z)
  obtain ⟨m,k,out,hout⟩ := inverse_adaptive_eventual cmp z hc hd b (discover_sound _ _ hc _ _ _ hb) tol ht
  obtain ⟨l,hl⟩ := eventually_atTop.mp (valid_check_eventual lower p hp)
  let fuel := max l (max n m)
  have hf : validCheck lower p fuel = true := hl fuel (le_max_left _ _)
  have hn : n ≤ fuel := (le_max_left n m).trans (le_max_right l _)
  have hm : m ≤ fuel := (le_max_right n m).trans (le_max_right l _)
  refine ⟨fuel,k,out,?_⟩
  unfold WAuto inverseAuto
  rw [ite_eq_left hf,discover_persistent cmp symmetricGrid n fuel hn b hb]
  exact seek_persistent _ _ m fuel hm _ hout

/-- Construct the derivative enclosure from the certified inverse bracket.
    This rejects when the interval may touch the branch point. -/
def WJetFrom (b : Bounds) (n : ℕ) : Option (ScalarJet Bounds) := do
  let e : Bounds := ⟨(expScaled b.lo n).lo,(expScaled b.hi n).hi⟩
  let d := product e (shift b 1)
  let i ← reciprocal d
  pure ⟨b,i,neg (product (product e (shift b 2)) (natPowBounds i 3))⟩

theorem W_jet_from_sound (lower : Bool) (p : ℝ) (_hp : valid lower p) (b : Bounds)
    (hb : b.encloses (W lower p)) (n : ℕ) (out : ScalarJet Bounds) (h : WJetFrom b n = some out) :
    out.encloses (WExact lower p) := by
  let w := W lower p
  let e : Bounds := ⟨(expScaled b.lo n).lo,(expScaled b.hi n).hi⟩
  have he : e.encloses (Real.exp w) := ⟨(exp_scaled_sound b.lo n).1.trans (Real.exp_monotone hb.1),
    (Real.exp_monotone hb.2).trans (exp_scaled_sound b.hi n).2⟩
  let d := product e (shift b 1)
  have hd : d.encloses (LambertWReference.slope w) := by
    have hh := product_sound _ _ _ _ he (shift_sound b 1 w hb)
    simpa [d,LambertWReference.slope,add_comm] using hh
  change (do let i ← reciprocal d; pure ⟨b,i,neg (product (product e (shift b 2)) (natPowBounds i 3))⟩) = some out at h
  obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def,Option.some.injEq] at h
  subst out
  obtain ⟨_,hir⟩ := reciprocal_sound d i _ hd hi
  have hcurv : (product e (shift b 2)).encloses (LambertWReference.curvature w) := by
    simpa [LambertWReference.curvature,add_comm] using product_sound _ _ _ _ he (shift_sound b 2 w hb)
  refine ⟨hb,by simpa [WExact,w,one_div] using hir,?_⟩
  have hpw := nat_pow_bounds_sound i (1/LambertWReference.slope w) hir 3
  have hh := neg_sound _ _ (product_sound _ _ _ _ hcurv hpw)
  convert hh using 1
  simp [WExact,w,div_eq_mul_inv,inv_pow,neg_mul]

/-- Finite-budget value inversion followed by a guarded derivative enclosure. -/
def WJetAuto (lower : Bool) (p tol : ℚ) (fuel order : ℕ) : Option (ScalarJet Bounds) := do
  let (_,b) ← WAuto lower p tol fuel
  WJetFrom b order

theorem W_jet_auto_sound (lower : Bool) (p tol : ℚ) (fuel order : ℕ) (out : ScalarJet Bounds)
    (h : WJetAuto lower p tol fuel order = some out) :
    valid lower (p:ℝ) ∧ IsJet (W lower) (p:ℝ) (WExact lower p) ∧ out.encloses (WExact lower p) := by
  obtain ⟨⟨k,b⟩,hb,hj⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hp,he,_⟩ := W_auto_sound lower p tol fuel k b hb
  exact ⟨hp,W_jet lower p hp,W_jet_from_sound lower p hp b he order out hj⟩

end AxiomADResearch.LambertWCertificates
