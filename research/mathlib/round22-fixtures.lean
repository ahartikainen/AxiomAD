import ShapeJetCertificates
import LogProbabilityJets

open AxiomADResearch BinaryRangeReduction ShapeJetCertificates LogProbabilityJets
open ShapeNumericalCertificates LogPowerMass

/-- The expected values are independent high-precision approximations.
    These coarse tolerances test the rational certificates, not native ULPs. -/
def check (name : String) (v : Bounds) (ref tol : ℚ) : IO Unit := do
  if v.accept ref tol then IO.println s!"PASS {name}"
  else throw (IO.userError s!"FAIL {name}: interval {(10000*v.lo).floor}, {(10000*v.hi).ceil} (scaled by 10000)")

def checkOption (name : String) (v : Option Bounds) (ref tol : ℚ) : IO Unit := do
  match v with
  | none => throw (IO.userError s!"FAIL {name}: rejected")
  | some b => check name b ref tol

def requireSome {α : Type} (name : String) (v : Option α) : IO α := do
  match v with
  | some b => pure b
  | none => throw (IO.userError s!"FAIL {name}: rejected")

def reject {α : Type} (name : String) (v : Option α) : IO Unit := do
  if v.isNone then IO.println s!"PASS {name}" else throw (IO.userError s!"FAIL {name}")

#eval do
  let g ← requireSome "gamma0" (gammaJetFull (1/2) 1 4 64 12)
  check "gamma0 value" g.value (84270079294971487/100000000000000000) 0.12
  check "gamma0 da" g.da (-38983726432851058/100000000000000000) 0.35
  check "gamma0 dx" g.dx (20755374871029735/100000000000000000) 0.1
  check "gamma0 daa" g.daa (-21349996749544507/100000000000000000) 1.5
  check "gamma0 dax" g.dax (40753386653099994/100000000000000000) 0.2
  check "gamma0 dxx" g.dxx (-31133062306544603/100000000000000000) 0.1
#eval do
  let g ← requireSome "gamma1" (gammaJetFull 2 (3/2) 4 64 12)
  check "gamma1 value" g.value (44217459962892543/100000000000000000) 0.12
  check "gamma1 da" g.da (-31348863782507932/100000000000000000) 0.35
  check "gamma1 dx" g.dx (33469524022264474/100000000000000000) 0.1
  check "gamma1 daa" g.daa (10058919839254356/100000000000000000) 1.5
  check "gamma1 dax" g.dax (-579666283798989/100000000000000000) 0.2
  check "gamma1 dxx" g.dxx (-11156508007421491/100000000000000000) 0.1
#eval do
  let g ← requireSome "beta0" (betaJetFull (1/2) (1/2) (1/4) 4 64 12)
  check "beta0 value" g.value (33333333333333333/100000000000000000) 0.12
  check "beta0 da" g.da (-64613189443890103/100000000000000000) 0.4
  check "beta0 db" g.db (43075459629260069/100000000000000000) 0.4
  check "beta0 dx" g.dx (73510519389572273/100000000000000000) 0.25
  check "beta0 daa" g.daa (146216361497620128/100000000000000000) 2
  check "beta0 dab" g.dab (-32791405236516188/100000000000000000) 1.5
  check "beta0 dbb" g.dbb (-53755700683058502/100000000000000000) 2
  check "beta0 dax" g.dax (0/100000000000000000) 0.6
  check "beta0 dbx" g.dbx (80759559947759449/100000000000000000) 0.6
  check "beta0 dxx" g.dxx (-98014025852763031/100000000000000000) 0.3
#eval do
  let g ← requireSome "beta1" (betaJetFull 2 3 (2/5) 4 64 12)
  check "beta1 value" g.value (52480000000000000/100000000000000000) 0.12
  check "beta1 da" g.da (-24086937608755658/100000000000000000) 0.4
  check "beta1 db" g.db (15634433641359877/100000000000000000) 0.4
  check "beta1 dx" g.dx (172800000000000000/100000000000000000) 0.25
  check "beta1 daa" g.daa (5839660125154111/100000000000000000) 2
  check "beta1 dab" g.dab (892340767003427/100000000000000000) 1.5
  check "beta1 dbb" g.dbb (-3572935927737489/100000000000000000) 2
  check "beta1 dax" g.dax (28864961532146005/100000000000000000) 0.6
  check "beta1 dbx" g.dbx (12529332213236810/100000000000000000) 0.6
  check "beta1 dxx" g.dxx (-144000000000000000/100000000000000000) 0.3

#eval do
  reject "gamma jet zero threshold" (gammaJetFull 1 0 1 8 8)
  reject "gamma jet invalid shape" (gammaJetFull 0 1 1 8 8)
  reject "beta jet endpoint" (betaJetFull 1 1 1 1 8 8)
  reject "beta jet invalid shape" (betaJetFull 1 (-1) (1/2) 1 8 8)
  reject "log score denominator spans zero" (logFirst ⟨-1,1⟩ ⟨1,1⟩)
  reject "log Hessian denominator spans zero" (logSecond ⟨0,1⟩ ⟨1,1⟩ ⟨1,1⟩ ⟨1,1⟩)
  reject "unsupported log weight order" (logMass 1 0 1 3 8)
  reject "gamma cell crosses sign change" (gammaMomentCell 1 (1/2) 2 1 8)
  checkOption "exact log derivative" (logFirst ⟨2,2⟩ ⟨3,3⟩) (3/2) 0
  checkOption "exact log mixed derivative" (logSecond ⟨2,2⟩ ⟨3,3⟩ ⟨4,4⟩ ⟨5,5⟩) (-1/2) 0
  checkOption "gamma log P" (gammaLogPFull (1/2) 1 4 64 12) (-17114331524104096/100000000000000000) 0.15
  checkOption "gamma direct log Q" (gammaLogQFull 2 20 28 5 64 16) (-1695547756227657700/100000000000000000) 0.5
  checkOption "beta log I" (betaLogIFull (1/2) (1/2) (1/4) 4 64 12) (-109861228866810969/100000000000000000) 0.2
  checkOption "beta direct log complement" (betaLogCcdfFull (1/2) 2 (3/4) 4 64 12) (-366043114231614392/100000000000000000) 0.25
