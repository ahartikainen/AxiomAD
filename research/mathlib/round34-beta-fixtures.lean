module
public import BetaInverseJets
public meta import BetaInverseJets
open AxiomADResearch.RationalQuadrature AxiomADResearch.IntervalConvergence
open AxiomADResearch.BetaAdaptiveReference AxiomADResearch.BetaInverseJets
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def contains (b : Interval) (v : ℚ) : Bool := decide (b.lo ≤ v ∧ v ≤ b.hi)

def checkCDF (name : String) (a b x v : ℚ) (n : Nat) : IO Unit := do
  match cdfBox a b x n with
  | none => throw (IO.userError (name ++ ": no enclosure"))
  | some z =>
    unless contains z v do throw (IO.userError (name ++ ": value not enclosed"))
    IO.println ("PASS " ++ name)

def checkJet (name : String) (a b z d dd : ℚ) (n : Nat) : IO Unit := do
  unless decide (guarded a b (point z) n) do throw (IO.userError (name ++ ": guard"))
  let j := jetBox a b (point z) n
  unless contains j.1 z && contains j.2.1 d && contains j.2.2 dd do
    throw (IO.userError (name ++ ": derivative not enclosed"))
  IO.println ("PASS " ++ name)

#eval show IO Unit from do
  checkCDF "uniform CDF" 1 1 (1/3) (1/3) 12
  checkCDF "polynomial beta(2,3) CDF" 2 3 (1/2) (11/16) 12
  checkCDF "left endpoint singularity beta(1/2,1)" (1/2) 1 (1/4) (1/2) 12
  checkCDF "right endpoint singularity beta(1,1/2)" 1 (1/2) (3/4) (1/2) 12
  checkCDF "two singular endpoints beta(1/2,1/2)" (1/2) (1/2) (1/2) (1/2) 12
  checkCDF "exact left endpoint" (1/2) (1/2) 0 0 0
  checkCDF "exact right endpoint" (1/2) (1/2) 1 1 0
  checkJet "uniform quantile jet" 1 1 (1/3) 1 0 16
  checkJet "square quantile jet" (1/2) 1 (1/4) 1 2 16
  checkJet "reflected square quantile jet" 1 (1/2) (3/4) 1 (-2) 16
  match inverse 1 1 (1/3) (1/2) 200 with
  | none => throw (IO.userError "inverse uniform search")
  | some (_,z) =>
    unless contains z (1/3) && AxiomADResearch.AdaptiveInverse.narrow (1/2) z do
      throw (IO.userError "inverse uniform enclosure")
    IO.println "PASS inverse uniform search"
  match auto 1 1 (1/2) 1 200 with
  | none => throw (IO.userError "inverse jet uniform search")
  | some (_,j) =>
    unless good 1 j && contains j.1 (1/2) && contains j.2.1 1 && contains j.2.2 0 do
      throw (IO.userError "inverse jet uniform enclosure")
    IO.println "PASS inverse uniform jet search"
  unless (cdfBox 0 1 (1/2) 2).isNone && (cdfBox 1 (-1) (1/2) 2).isNone &&
      (cdfBox 1 1 (-1) 2).isNone && (cdfBox 1 1 2 2).isNone &&
      (auto 1 1 0 1 5).isNone && (auto 1 1 1 1 5).isNone && (auto 1 1 (1/2) 0 5).isNone do
    throw (IO.userError "domain rejection")
  IO.println "PASS 7 domain rejection checks"
