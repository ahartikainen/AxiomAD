import ShapeMomentCalculus

namespace AxiomADResearch.NormalizedShapeMoments
open ShapeMomentCalculus GammaDerivativeCertificates Real Set Filter MeasureTheory
open scoped Topology

/-- The derivative of the positive gamma normalizer expressed through the
    independently verified derivative of log Gamma. -/
theorem gamma_derivative_score (a : ℝ) (ha : 0 < a) :
    HasDerivAt Real.Gamma (Real.Gamma a * psi a) a := by
  have h := (Real.hasDerivAt_Gamma_of_pos ha)
  have he := (h.log (Real.Gamma_pos_of_pos ha).ne').deriv
  change psi a = _ at he
  rw [he, mul_div_cancel₀ _ (Real.Gamma_pos_of_pos ha).ne']
  exact h

/-- A common exact normalization contract, used for both incomplete families. -/
theorem normalized_deriv {f n : ℝ → ℝ} {a f' s : ℝ}
    (hf : HasDerivAt f f' a) (hn : HasDerivAt n (n a*s) a) (h0 : n a ≠ 0) :
    HasDerivAt (fun t => f t/n t) (f'/n a-s*(f a/n a)) a := by
  convert hf.div hn h0 using 1
  field_simp

/-- If the moment recurrence is M'_j = M_{j+1} - s M_j, its
    second derivative includes the derivative of the normalization score. -/
theorem normalized_second {m0 m1 m2 score : ℝ → ℝ} {a score' : ℝ}
    (h0 : HasDerivAt m0 (m1 a-score a*m0 a) a)
    (h1 : HasDerivAt m1 (m2 a-score a*m1 a) a)
    (hs : HasDerivAt score score' a) :
    HasDerivAt (fun t => m1 t-score t*m0 t)
      (m2 a-2*score a*m1 a+(score a^2-score')*m0 a) a := by
  convert h1.sub (hs.mul h0) using 1
  ring

end AxiomADResearch.NormalizedShapeMoments
