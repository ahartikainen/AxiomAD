import StableLogDifferenceJet
open AxiomADResearch BinaryRangeReduction FiniteJetCertificates StableLogDifferenceJet
#eval do
  match logDiffJet 2 1 24 with
  | none => throw (IO.userError "FAIL log_diff valid input rejected")
  | some j =>
    let xs : List (String × Bounds × ℚ) := [("value",j.value,1.541324854612918),("dx",j.grad 0,1.581976706869326),
      ("dy",j.grad 1,-0.581976706869326),("dxx",j.hess 0 0,-0.9206735942077923),
      ("dxy",j.hess 0 1,0.9206735942077923),("dyx",j.hess 1 0,0.9206735942077923),
      ("dyy",j.hess 1 1,-0.9206735942077923)]
    for (name,b,v) in xs do
      if Bounds.accept b v 0.000000001 then IO.println s!"PASS log_diff {name}"
      else throw (IO.userError s!"FAIL log_diff {name}")
  if (logDiffJet 1 1 24).isNone then IO.println "PASS log_diff equal inputs" else throw (IO.userError "FAIL log_diff equal inputs")
  if (logDiffJet 1 2 24).isNone then IO.println "PASS log_diff reversed inputs" else throw (IO.userError "FAIL log_diff reversed inputs")
