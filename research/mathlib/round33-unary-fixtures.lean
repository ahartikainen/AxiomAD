module
public import NativeIntervalUnary
public meta import NativeIntervalUnary

open AxiomADResearch.NativeUnaryAdmission AxiomADResearch.NativeIntervalUnary
open AxiomADResearch.RationalQuadrature AxiomADResearch.ScalarJetReference
set_option maxHeartbeats 0
set_option maxRecDepth 8192

-- Exact-point magnitude guards are specific to the operations, not global.
#eval show IO Unit from do
  let x : Nat := 4638707616191610880 -- 128
  let nx : Nat := 13862079653046386688 -- -128
  let sq : Nat := 4670232813583204352 -- 16384
  let dsq : Nat := 4643211215818981376 -- 256
  let negOne : Nat := 13830554455654793216
  unless checkGradientWide .neg x nx negOne 28 0 0 &&
      checkGradientWide .square x sq dsq 28 0 0 &&
      !(checkGradientWide .square x sq negOne 28 0 0) &&
      !(checkGradientWide .exp x x x 28 1 1) do
    throw (IO.userError "wide unary point tests")
  IO.println "PASS 4 wide-point checks"

#eval show IO Unit from do
  let some j := referenceInterval .square ⟨-2,3⟩ 28 | throw (IO.userError "square box")
  unless decide (j.value.lo ≤ 0 ∧ 9 ≤ j.value.hi ∧ j.first.lo ≤ -4 ∧ 6 ≤ j.first.hi ∧
      j.second.lo = 2 ∧ j.second.hi = 2) do
    throw (IO.userError "square interval enclosure")
  unless (referenceInterval .inv ⟨-1,1⟩ 28).isNone &&
      (referenceInterval .log ⟨0,2⟩ 28).isNone &&
      (referenceInterval .exp ⟨-65,1⟩ 28).isNone &&
      (referenceInterval .neg ⟨1,2⟩ 65).isNone do
    throw (IO.userError "interval guard")
  IO.println "PASS 5 interval enclosure/guard checks"
