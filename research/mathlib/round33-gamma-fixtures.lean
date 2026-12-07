module
public import GammaPointConvergence
public meta import GammaPointConvergence
open AxiomADResearch.GammaPointConvergence AxiomADResearch.RationalQuadrature AxiomADResearch.ScalarJetReference
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def test (name : String) (f : Family) (x v d c tol : ℚ) (budget : Nat) : IO Unit := do
  match search f x tol budget with
  | none => throw (IO.userError (name ++ ": no certificate"))
  | some j =>
    unless decide (NarrowJet tol j ∧ j.value.lo ≤ v ∧ v ≤ j.value.hi ∧ j.first.lo ≤ d ∧ d ≤ j.first.hi ∧ j.second.lo ≤ c ∧ c ≤ j.second.hi) do
      throw (IO.userError (name ++ ": sample or width outside enclosure"))
    IO.println ("PASS " ++ name)

#eval show IO Unit from do
  test "gamma(1)" .gamma 1 1 (-0.57721566490153286) 1.978111990655945 2 300
  test "lgamma(1)" .lgamma 1 0 (-0.57721566490153286) 1.6449340668482264 1 300
  test "digamma(1)" .psi 1 (-0.57721566490153286) 1.6449340668482264 (-2.4041138063191886) 1 300
  test "trigamma(1)" (.poly 1) 1 1.6449340668482264 (-2.4041138063191886) 6.493939402266829 1 300
  test "polygamma(2,-1/2)" (.poly 2) (-1/2) (-0.82879664423431999) 193.409091034002437 (-3.474249826667225) 10 300
  unless (search .gamma 0 1 20).isNone && (search .lgamma (-2) 1 20).isNone && (search (.poly 0) 1 1 20).isNone && (search .psi 1 0 20).isNone && (search .gamma 1 1 0).isNone do
    throw (IO.userError "domain/budget guard")
  IO.println "PASS 5 domain/budget guards"
