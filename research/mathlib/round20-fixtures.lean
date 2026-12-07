import InverseTrigCertificates
import InverseHyperbolicCertificates
import InverseNormalCertificate

open AxiomADResearch
open BinaryRangeReduction InverseTrigCertificates InverseHyperbolicCertificates InverseNormalCertificate

def check (name : String) (v : Option Bounds) (ref tol : ℚ) : IO Unit := do
  if (v.map (fun b => b.accept ref tol)).getD false then
    IO.println s!"PASS {name}"
  else throw (IO.userError s!"FAIL {name}")

def reject (name : String) (v : Option Bounds) : IO Unit := do
  if v.isNone then IO.println s!"PASS {name}"
  else throw (IO.userError s!"FAIL {name}")

#eval do
  check "atan zero" (atanFull 0 24 24) 0 0
  check "atan one" (atanFull 1 24 24) 0.7853981633974483 0.000000001
  check "atan half" (atanFull (1/2) 24 24) 0.4636476090008061 0.000000001
  check "atan two" (atanFull 2 24 24) 1.1071487177940905 0.000000001
  check "atan negative huge" (atanFull (-100000000000000000000) 24 24) (-1.5707963267948966) 0.000000001
  check "asin half" (asinFull (1/2) 0.8660254037844386 0.8660254037844387 24 24) 0.5235987755982989 0.000000001
  check "asin negative endpoint" (asinFull (-1) 0 0 24 24) (-1.5707963267948966) 0.000000001
  check "acos half" (acosFull (1/2) 0.8660254037844386 0.8660254037844387 24 24) 1.0471975511965976 0.000000001
  check "acos endpoint" (acosFull (-1) 0 0 24 24) 3.141592653589793 0.000000001
  reject "asin outside domain" (asinFull 2 0 1 24 24)
  reject "asin invalid sqrt" (asinFull (1/2) 1 2 24 24)
  reject "asin zero-crossing divisor" (asinFull (1/2) 0 1 24 24)
  check "asinh negative one" (asinhFull (-1) 1.4142135623730950 1.4142135623730951 24) (-0.8813735870195430) 0.000000001
  check "acosh two" (acoshFull 2 1.7320508075688772 1.7320508075688773 24) 1.3169578969248167 0.000000001
  check "acosh one" (acoshFull 1 0 0 24) 0 0.000000001
  reject "acosh outside domain" (acoshFull 0 0 1 24)
  check "atanh half" (atanhFull (1/2) 24) 0.5493061443340549 0.000000001
  check "atanh zero" (atanhFull 0 24) 0 0.000000001
  reject "atanh pole" (atanhFull 1 24)
  check "normal median bracket" (quantileBracket (1/2) (-1/10) (1/10) (1/64) 256 12 12) 0 0.1
  check "normal 0.975 bracket" (quantileBracket 0.975 1.8 2.2 (1/64) 256 12 12) 1.959963984540054 0.25
  reject "normal incorrect bracket" (quantileBracket (1/2) 1 2 (1/32) 160 12 12)
  reject "normal invalid probability" (quantileBracket 1 1 2 (1/32) 160 12 12)
