import NormalParameterJets
open AxiomADResearch BinaryRangeReduction FiniteJetCertificates NormalParameterJets
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private def checkJoint {n : ℕ} (name : String) (b : Option (Jet n Bounds)) (ref : Jet n ℚ) (tol : ℚ) : IO Unit := do
  let some j := b | throw (IO.userError s!"FAIL {name}: rejected")
  unless j.value.accept ref.value tol do throw (IO.userError s!"FAIL {name} value")
  for i in List.finRange n do
    unless (j.grad i).accept (ref.grad i) tol do throw (IO.userError s!"FAIL {name} grad {i}")
    for k in List.finRange n do
      unless (j.hess i k).accept (ref.hess i k) tol do throw (IO.userError s!"FAIL {name} hess {i},{k}")
  IO.println s!"PASS {name}"
private def reject {α : Type} (name : String) (b : Option α) : IO Unit := do
  if b.isNone then IO.println s!"PASS reject {name}" else throw (IO.userError s!"FAIL reject {name}")
#eval checkJoint "normal cdf 0" (normalParameterBounds true false 0 0 1 (1/4) 16 6 6) ⟨(500000000000000000000000/1000000000000000000000000),![(398942280401432677939946/1000000000000000000000000),(-398942280401432677939946/1000000000000000000000000),(0/1000000000000000000000000)],![![(0/1000000000000000000000000),(0/1000000000000000000000000),(-398942280401432677939946/1000000000000000000000000)],![(0/1000000000000000000000000),(0/1000000000000000000000000),(398942280401432677939946/1000000000000000000000000)],![(-398942280401432677939946/1000000000000000000000000),(398942280401432677939946/1000000000000000000000000),(0/1000000000000000000000000)]]⟩ 1.5
#eval checkJoint "normal log ccdf 0" (normalParameterBounds false true 0 0 1 (1/4) 16 6 6) ⟨(-693147180559945309417232/1000000000000000000000000),![(-797884560802865355879892/1000000000000000000000000),(797884560802865355879892/1000000000000000000000000),(0/1000000000000000000000000)],![![(-636619772367581343075535/1000000000000000000000000),(636619772367581343075535/1000000000000000000000000),(797884560802865355879892/1000000000000000000000000)],![(636619772367581343075535/1000000000000000000000000),(-636619772367581343075535/1000000000000000000000000),(-797884560802865355879892/1000000000000000000000000)],![(797884560802865355879892/1000000000000000000000000),(-797884560802865355879892/1000000000000000000000000),(0/1000000000000000000000000)]]⟩ 1.5
#eval reject "zero scale" (normalParameterBounds true true 1 0 0 (1/64) 4 4 4)
#eval reject "negative scale" (normalParameterBounds false false 1 0 (-1) (1/64) 4 4 4)
#eval checkJoint "standardization full rational jet" (some (pointJet (standardizedRational 1 4 2 2))) ⟨1,![1/2,-1/2,-1/2],![![0,0,-1/4],![0,0,1/4],![-1/4,1/4,1/2]]⟩ 0
