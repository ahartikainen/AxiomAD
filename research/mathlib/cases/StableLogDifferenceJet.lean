import FiniteJetCertificates

namespace AxiomADResearch.StableLogDifferenceJet
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open ShapeJetCertificates FiniteJetCertificates Real Filter Set
open scoped Topology
set_option maxHeartbeats 600000

noncomputable def logDiff (x y : ℝ) : ℝ := Real.log (Real.exp x-Real.exp y)
noncomputable def logGap (d : ℝ) : ℝ := Real.log (1-Real.exp d)
noncomputable def gapScore (d : ℝ) : ℝ := Real.exp d/(1-Real.exp d)
noncomputable def gapCurvature (d : ℝ) : ℝ := Real.exp d/(1-Real.exp d)^2

theorem gap_positive (d : ℝ) (hd : d < 0) : 0 < 1-Real.exp d := by
  have h := Real.exp_lt_exp.mpr hd
  rw [Real.exp_zero] at h
  linarith

theorem log_diff_identity (x y : ℝ) (h : y < x) : logDiff x y = x+logGap (y-x) := by
  have hp := gap_positive (y-x) (by linarith)
  unfold logDiff logGap
  rw [show Real.exp x-Real.exp y = Real.exp x*(1-Real.exp (y-x)) by
    rw [Real.exp_sub]; field_simp [(Real.exp_pos x).ne']]
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp]

theorem log_gap_derivative (d : ℝ) (hd : d < 0) : HasDerivAt logGap (-gapScore d) d := by
  have h := ((Real.hasDerivAt_exp d).const_sub 1).log (gap_positive d hd).ne'
  change HasDerivAt (fun t => Real.log (1-Real.exp t)) (-(Real.exp d/(1-Real.exp d))) d
  simpa [neg_div] using h

theorem gap_score_derivative (d : ℝ) (hd : d < 0) : HasDerivAt gapScore (gapCurvature d) d := by
  have h := (Real.hasDerivAt_exp d).div ((Real.hasDerivAt_exp d).const_sub 1) (gap_positive d hd).ne'
  change HasDerivAt (fun t => Real.exp t / (1-Real.exp t)) (gapCurvature d) d
  convert h using 1
  unfold gapCurvature
  field_simp [(gap_positive d hd).ne']
  ring

theorem log_gap_second (d : ℝ) (hd : d < 0) : HasDerivAt (deriv logGap) (-gapCurvature d) d := by
  have he : deriv logGap =ᶠ[𝓝 d] fun t => -gapScore t := by
    filter_upwards [Iio_mem_nhds hd] with t ht
    exact (log_gap_derivative t ht).deriv
  exact (gap_score_derivative d hd).neg.congr_of_eventuallyEq he

noncomputable def logDiffGradient (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (1+gapScore (p.2-p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
  gapScore (p.2-p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem log_diff_fderiv (p : ℝ × ℝ) (hp : p.2 < p.1) :
    HasFDerivAt (fun q : ℝ × ℝ => logDiff q.1 q.2) (logDiffGradient p) p := by
  have hf : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have hg : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h := hf.add ((log_gap_derivative (p.2-p.1) (by linarith)).hasFDerivAt.comp p (hg.sub hf))
  have he : (fun q : ℝ × ℝ => logDiff q.1 q.2) =ᶠ[𝓝 p] fun q => q.1+logGap (q.2-q.1) := by
    filter_upwards [continuousAt_snd.eventually_lt continuousAt_fst hp] with q hq
    exact log_diff_identity _ _ hq
  apply HasFDerivAt.congr_of_eventuallyEq _ he
  convert h using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro q
  simp [logDiffGradient,smul_eq_mul]
  ring

/-- Actual Hessian action along an arbitrary curve, including both active
arguments. Coordinate rows have opposite signs. -/
theorem log_diff_grad_curve (x y : ℝ → ℝ) (t dx dy : ℝ)
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) (hp : y t < x t) :
    HasDerivAt (fun u => (1+gapScore (y u-x u),-gapScore (y u-x u)))
      (gapCurvature (y t-x t)*(dy-dx),-gapCurvature (y t-x t)*(dy-dx)) t := by
  have h := (gap_score_derivative (y t-x t) (by linarith)).comp t (hy.sub hx)
  convert (h.const_add 1).prodMk h.neg using 1
  · rfl
  · simp only [neg_mul]

def logDiffJet (x y : ℚ) (order : ℕ) : Option (Jet 2 Bounds) :=
  if y < x then do
    let v ← log1mExpFull (y-x) order
    let e ← expFull (y-x) order
    let den := shift (neg e) 1
    let s ← quotient e den
    let c ← quotient e (product den den)
    pure ⟨shift v x, ![shift s 1,neg s], ![![neg c,c],![c,neg c]]⟩
  else none

noncomputable def exactJet (x y : ℝ) : Jet 2 ℝ :=
  let s := gapScore (y-x)
  let c := gapCurvature (y-x)
  ⟨logDiff x y, ![1+s,-s], ![![-c,c],![c,-c]]⟩

theorem log_diff_jet_sound (x y : ℚ) (order : ℕ) (b : Jet 2 Bounds)
    (h : logDiffJet x y order = some b) : y < x ∧ b.encloses (exactJet x y) := by
  unfold logDiffJet at h
  split at h
  next hx =>
    rcases Option.bind_eq_some_iff.mp h with ⟨v,hv,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨e,he,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨s,hs,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨c,hc,h⟩
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    have hl := (log1mexp_full_sound _ _ _ hv).2
    have hex := exp_full_sound _ _ _ he
    push_cast at hl hex
    have hd := shift_sound (neg e) 1 _ (neg_sound _ _ hex)
    have hd' : (shift (neg e) 1).encloses (1-Real.exp ((y:ℝ)-x)) := by
      push_cast at hd
      convert hd using 1
      ring
    have hscore : s.encloses (gapScore ((y:ℝ)-x)) := (quotient_sound _ _ _ _ _ hex hd' hs).2
    have hcurv : c.encloses (gapCurvature ((y:ℝ)-x)) := by
      simpa only [gapCurvature,pow_two] using (quotient_sound _ _ _ _ _ hex (product_sound _ _ _ _ hd' hd') hc).2
    have hval := shift_sound v x _ hl
    have hval' : (shift v x).encloses (logDiff x y) := by
      rw [log_diff_identity _ _ (by exact_mod_cast hx)]
      convert hval using 1
      unfold logGap
      ring
    have hscore' : (shift s 1).encloses (1+gapScore ((y:ℝ)-x)) := by
      have hh := shift_sound s 1 _ hscore
      push_cast at hh
      convert hh using 1
      ring
    refine ⟨hx,hval',?_,?_⟩
    · intro i; fin_cases i <;> first | exact hscore' | exact neg_sound _ _ hscore
    · intro i j; fin_cases i <;> fin_cases j <;> first | exact hcurv | exact neg_sound _ _ hcurv
  next _ => contradiction

end AxiomADResearch.StableLogDifferenceJet
