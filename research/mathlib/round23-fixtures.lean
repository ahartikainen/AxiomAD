import CertifiedBisection
import FiniteJetCertificates
import NormalTailJets
import BranchDerivatives

open AxiomADResearch BinaryRangeReduction CertifiedBisection ComplementShapeJets FiniteJetCertificates NormalTailJets

/-- Independent decimal reference values with explicit absolute tolerances. -/
def check (name : String) (v : Bounds) (ref tol : ℚ) : IO Unit := do
  if v.accept ref tol then IO.println s!"PASS {name}"
  else throw (IO.userError s!"FAIL {name}: interval {(10000*v.lo).floor}, {(10000*v.hi).ceil} (scaled by 10000)")

def requireSome {α : Type} (name : String) (v : Option α) : IO α := do
  match v with
  | none => throw (IO.userError s!"FAIL {name}: rejected")
  | some b => pure b

def reject {α : Type} (name : String) (v : Option α) : IO Unit := do
  if v.isNone then IO.println s!"PASS {name}" else throw (IO.userError s!"FAIL {name}")

#eval do
  let b ← requireSome "sqrt2" (sqrtAuto 2 32)
  check "sqrt2 enclosure" b 1.414213562373095 0.000000001
  if width b = 2/2^32 then IO.println "PASS sqrt2 width" else throw (IO.userError "FAIL sqrt2 width")
  let b ← requireSome "sqrt tiny" (sqrtAuto (1/1000000000000) 48)
  check "sqrt tiny" b 0.000001 0.00000000000001
  reject "sqrt negative" (sqrtAuto (-1) 32)
  let b ← requireSome "normal refinement" (normalRefine (3/4) 0 2 (1/32) 160 12 12 2)
  check "normal quantile refinement" b 0.674489750196082 0.4
  if width b = 1/2 then IO.println "PASS quantile width" else throw (IO.userError "FAIL quantile width")
  reject "normal undecidable midpoint" (normalRefine (1/2) (-1) 1 (1/32) 160 12 12 1)

#eval do
  let g ← requireSome "upper gamma" (gammaUpperJet (1/2) 1 24 6 64 12)
  check "Q value" g.value 0.157299207050285 0.12
  check "Q da" g.da 0.389837264328511 0.5
  check "Q dx" g.dx (-0.207553748710297) 0.1
  check "Q daa" g.daa 0.213499967495445 2
  check "Q dax" g.dax (-0.407533866530999) 0.2
  check "Q dxx" g.dxx 0.311330623065446 0.1
  reject "Q invalid shape" (gammaUpperJet 0 1 24 2 8 8)
  reject "Q invalid cutoff" (gammaUpperJet 1 2 1 2 8 8)

#eval do
  let g ← requireSome "upper beta" (betaUpperJet 2 3 (2/5) 4 64 12)
  check "beta upper value" g.value 0.4752 0.12
  check "beta upper da" g.da 0.240869376087557 0.4
  check "beta upper db" g.db (-0.156344336413599) 0.4
  check "beta upper dx" g.dx (-1.728) 0.25
  check "beta upper daa" g.daa (-0.0583966012515411) 2
  check "beta upper dab" g.dab (-0.00892340767003427) 1.5
  check "beta upper dbb" g.dbb 0.0357293592773749 2
  check "beta upper dax" g.dax (-0.28864961532146005) 0.6
  check "beta upper dbx" g.dbx (-0.1252933221323681) 0.6
  check "beta upper dxx" g.dxx 1.44 0.3
  reject "beta upper invalid threshold" (betaUpperJet 1 1 1 1 8 8)
  let j := gammaBounds {value := ⟨2,2⟩, da := ⟨3,3⟩, dx := ⟨4,4⟩, daa := ⟨1,1⟩, dax := ⟨5,5⟩, dxx := ⟨6,6⟩}
  let l ← requireSome "log mixed" (logCoordinate j 0 1 16)
  check "log mixed value" l.value 0.693147180559945 0.000001
  check "log mixed di" l.di (3/2) 0
  check "log mixed dj" l.dj 2 0
  check "log mixed dij" l.dij (-1/2) 0
  check "HVP row 0" (hvpBounds j ![2,3] 0) 17 0
  check "HVP row 1" (hvpBounds j ![2,3] 1) 28 0
  let bad : Jet 2 Bounds := { j with value := ⟨0,2⟩ }
  reject "log jet zero-crossing" (logCoordinate bad 0 1 16)

#eval do
  let j ← requireSome "normal tail 40" (normalLogTailJet 40 (1/4000) 800 12 12)
  check "normal logccdf 40" j.value (-804.6084420137538) 0.05
  check "normal logccdf 40 first" j.first (-40.02496884720726) 0.5
  check "normal logccdf 40 second" j.second (-0.9993773316214086) 40
  let v ← requireSome "normal location scale" (normalLocationScaleJet true (-4) 0 2 1 0 1 (1/64) 256 12 12)
  check "normal location scale value" v.value (-3.783184333682032) 0.05
  check "normal location scale first" v.first 3.55982329923426 0.2
  check "normal location scale second" v.second (-5.55269532330258) 2
  reject "normal location scale invalid" (normalLocationScaleJet false 0 0 0 1 1 1 (1/32) 8 8 8)
