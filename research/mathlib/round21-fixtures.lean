import GeneralGammaDerivatives
import NormalQuantileExistence
import BranchDomainCertificates
import IncompleteBetaCertificates
import IncompleteGammaTail
import InverseFunctionDerivatives

open AxiomADResearch
open BinaryRangeReduction GeneralGammaCertificates GeneralGammaDerivatives NormalQuantileExistence
open BranchDomainCertificates IncompleteBetaCertificates IncompleteGammaCertificates IncompleteGammaTail

/-- The expected values are independent reference approximations. The exact
    interval is required to lie inside the full fixture tolerance. -/
def check (name : String) (v : Option Bounds) (ref tol : ℚ) : IO Unit := do
  if (v.map (fun b => b.accept ref tol)).getD false then
    IO.println s!"PASS {name}"
  else throw (IO.userError s!"FAIL {name}")

def reject (name : String) (v : Option Bounds) : IO Unit := do
  if v.isNone then IO.println s!"PASS {name}"
  else throw (IO.userError s!"FAIL {name}")

#eval do
  check "gamma negative half" (gammaShifted (-1/2) 1 64 16) (-3.544907701811032) 0.06
  check "gamma negative three halves" (gammaShifted (-3/2) 2 64 16) 2.363271801207355 0.04
  check "lgamma negative half" (lgammaShifted (-1/2) 1 64 16) 1.265512123484645 0.02
  check "digamma negative half" (psiShifted (-1/2) 1 64 16) 0.03648997397857652 0.02
  check "trigamma negative half" (trigammaShifted (-1/2) 1 32) 8.934802200544679 0.002
  reject "gamma pole zero" (gammaShifted 0 1 8 8)
  reject "gamma pole negative integer" (gammaShifted (-2) 3 8 8)
  reject "lgamma negative integer" (lgammaShifted (-2) 3 8 8)
  reject "digamma negative integer" (psiShifted (-2) 3 8 8)
  reject "trigamma negative integer" (trigammaShifted (-2) 3 8)
  reject "gamma insufficient shift" (gammaShifted (-3/2) 1 8 8)
  check "atan2 first quadrant" (atan2Full 1 1 16 16) 0.7853981633974483 0.000000001
  check "atan2 second quadrant" (atan2Full 1 (-1) 16 16) 2.356194490192345 0.000000001
  check "atan2 third quadrant" (atan2Full (-1) (-1) 16 16) (-2.356194490192345) 0.000000001
  check "atan2 fourth quadrant" (atan2Full (-1) 1 16 16) (-0.7853981633974483) 0.000000001
  check "atan2 positive y axis" (atan2Full 1 0 16 16) 1.5707963267948966 0.000000001
  check "atan2 negative y axis" (atan2Full (-1) 0 16 16) (-1.5707963267948966) 0.000000001
  check "atan2 negative x axis" (atan2Full 0 (-1) 16 16) 3.141592653589793 0.000000001
  check "atan2 positive x axis" (atan2Full 0 1 16 16) 0 0
  reject "atan2 origin" (atan2Full 0 0 16 16)
  check "pow negative odd" (powGeneral (-2) 3 12) (-8) 0
  check "pow negative even" (powGeneral (-2) 4 12) 16 0
  check "pow negative reciprocal" (powGeneral (-2) (-3) 12) (-1/8) 0
  check "pow zero to zero" (powGeneral 0 0 12) 1 0
  check "pow zero to positive" (powGeneral 0 (1/2) 12) 0 0
  reject "pow zero to negative" (powGeneral 0 (-1) 12)
  reject "pow negative fractional" (powGeneral (-2) (1/2) 12)

#eval do
  check "gamma P singular endpoint" (gammaPFull (1/2) 1 4 64 12) 0.8427007929497149 0.08
  check "gamma P shape two" (gammaPFull 2 1 4 64 12) 0.26424111765711536 0.04
  check "gamma Q complement" (gammaQFull (1/2) 1 4 64 12) 0.15729920705028513 0.08
  check "gamma Q direct small tail" (gammaQDirect (1/2) 10 18 5 64 16) 0.00000774421643104408 0.000003
  check "gamma Q direct tiny tail" (gammaQDirect 2 20 28 5 64 16) 0.00000004328422607121 0.000000015
  reject "gamma nonpositive shape" (gammaPFull 0 1 2 8 8)
  reject "gamma negative threshold" (gammaPFull 1 (-1) 2 8 8)
  reject "gamma insufficient tail cutoff" (gammaQDirect 10 1 2 2 8 8)
  check "beta I singular shape" (betaIFull (1/2) (1/2) (1/4) 4 64 12) (1/3) 0.05
  check "beta I integer shapes" (betaIFull 2 3 (2/5) 4 64 12) 0.5248 0.08
  check "beta CCDF direct" (betaCcdfFull (1/2) 2 (3/4) 4 64 12) 0.02572142074250652 0.005
  check "beta I lower endpoint" (betaIFull (1/2) (1/2) 0 0 64 12) 0 0
  check "beta I upper endpoint" (betaIFull (1/2) (1/2) 1 0 1 8) 1 0
  reject "beta invalid first shape" (betaIFull 0 1 (1/2) 2 8 8)
  reject "beta invalid second shape" (betaIFull 1 0 (1/2) 2 8 8)
  reject "beta invalid threshold" (betaIFull 1 1 2 2 8 8)
