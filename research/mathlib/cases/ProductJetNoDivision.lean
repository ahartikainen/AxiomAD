import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace AxiomADResearch

/-- A list product jet uses the product rule and does not divide by factors. -/
noncomputable def productJet (x : Real) : List ((Real → Real) × Real) → Real × Real
  | [] => (1, 0)
  | p :: rest =>
    let r := productJet x rest
    (p.1 x * r.1, p.2 * r.1 + p.1 x * r.2)

noncomputable def productValue (t : Real) : List ((Real → Real) × Real) → Real
  | [] => 1
  | p :: rest => p.1 t * productValue t rest

theorem productJet_primal (x : Real) (ps : List ((Real → Real) × Real)) :
    (productJet x ps).1 = productValue x ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [productJet, productValue, ih]

theorem productJet_classical (x : Real) (ps : List ((Real → Real) × Real))
    (h : ∀ p ∈ ps, HasDerivAt p.1 p.2 x) :
    HasDerivAt (fun t => productValue t ps) (productJet x ps).2 x := by
  induction ps with
  | nil => simpa [productJet, productValue] using (hasDerivAt_const x (1 : Real))
  | cons p rest ih =>
    have hp := h p (by simp)
    have hr := ih (fun q hq => h q (by simp [hq]))
    simpa [productJet, productValue, productJet_primal] using hp.fun_mul hr

end AxiomADResearch
