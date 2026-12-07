import LogGammaCertificate
import OtherSpecialFunctions
import NormalDistributionCertificates

open AxiomADResearch
open BinaryRangeReduction GammaDerivativeCertificates LogGammaCertificate TrigRangeCertificates OtherSpecialFunctions NormalDistributionCertificates

/-- Independent decimal reference values with deliberately conservative absolute
    tolerances. These exercise the executable rational certificates, not native
    correct rounding. Invalid domains must fail closed. -/
def check (name : String) (v : Option Bounds) (ref tol : ℚ) : IO Unit := do
  if (v.map (fun b => b.accept ref tol)).getD false then
    IO.println s!"PASS {name}"
  else throw (IO.userError s!"FAIL {name}")

def reject (name : String) (v : Option Bounds) : IO Unit := do
  if v.isNone then IO.println s!"PASS {name}"
  else throw (IO.userError s!"FAIL {name}")

#eval do
  check "lgamma half" (lgammaFull (1/2) 32 20) 0.5723649429247 0.02
  check "lgamma 3.5" (lgammaFull (7/2) 32 20) 1.2009736023471 0.02
  check "gamma half" (gammaFull (1/2) 32 20) 1.7724538509055 0.04
  check "digamma half" (psiFull (1/2) 64 20) (-1.9635100260214) 0.02
  check "digamma 3.5" (psiFull (7/2) 64 20) 1.1031566406452 0.02
  check "trigamma half" (trigammaFull (1/2) 32) 4.9348022005447 0.002
  check "trigamma 3.5" (trigammaFull (7/2) 32) 0.3303577561002 0.002
  reject "lgamma zero" (lgammaFull 0 32 20)
  reject "digamma negative" (psiFull (-1) 32 20)
  reject "trigamma zero truncation" (trigammaFull 1 0)
  check "sin 1" ((sincosFull 1 24 24).map Prod.fst) 0.8414709848079 0.000000001
  check "cos -1" ((sincosFull (-1) 24 24).map Prod.snd) 0.5403023058681 0.000000001
  check "tan 1" (tanFull 1 24 24) 1.5574077246549 0.00000001
  check "sin 1e20" ((sincosFull 100000000000000000000 40 40).map Prod.fst) (-0.6452512852658) 0.00000001
  check "log2 8" (logBaseFull 2 8 24) 3 0.000000001
  reject "log base 1" (logBaseFull 1 8 24)
  check "sinh -1" (sinhFull (-1) 24) (-1.1752011936438) 0.000000001
  check "cosh 1" (coshFull 1 24) 1.5430806348152 0.000000001
  check "tanh extreme" (tanhFull (-1000) 24) (-1) 0.000000001
  check "normal logcdf -40" (normalLogCdfFull (-40) (1/4000) 400 12 12) (-804.60844201375) 0.05
  check "normal cdf -2" (normalCdfFull (-2) (1/16) 80 12 12) 0.0227501319482 0.005
  check "normal cdf +2" (normalCdfFull 2 (1/16) 80 12 12) 0.9772498680518 0.005
  check "normal logccdf 2" (normalLogCcdfFull 2 (1/64) 256 12 12) (-3.7831843336820) 0.05
  check "erf zero" (erfFull 0 (1/32) 160 12 12) 0 0.05
  check "erfc 1" (erfcFull 1 (1/32) 160 12 12) 0.1572992070503 0.02
