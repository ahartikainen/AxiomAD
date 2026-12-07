import NormalizedLogMixture
open AxiomADResearch BinaryRangeReduction ScalarJetAlgebra ScalarJetPrimitives ScalarJetExpression NamedScalarJets BinaryCurveJets FiniteLogReduction NormalizedLogMixture
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private def p : Budget := ⟨16,16,56⟩
private def check (name : String) (b : Option (ScalarJet Bounds)) (ref : ScalarJet ℚ) (tol : ℚ := 0.000001) : IO Unit := do
  match b with
  | none => throw (IO.userError s!"FAIL {name}: rejected")
  | some j =>
    if acceptJet j ref ⟨tol,tol,tol⟩ then IO.println s!"PASS {name}"
    else throw (IO.userError s!"FAIL {name}: tolerance")
private def reject {α : Type} (name : String) (b : Option α) : IO Unit := do
  if b.isNone then IO.println s!"PASS reject {name}" else throw (IO.userError s!"FAIL reject {name}")
private def cj (v d a : ℚ) : ScalarJet Bounds := ⟨point v,point d,point a⟩
#eval check "singleton" (normalizedMixtureCertificate (n := 2) [(.arg 0,.arg 1)] p ![cj (1000) (3) (-2),cj (-2) (1) (3)]) ⟨(-2000000000000000000000000/1000000000000000000000000),(1000000000000000000000000/1000000000000000000000000),(3000000000000000000000000/1000000000000000000000000)⟩
#eval check "two active" (normalizedMixtureCertificate (n := 4) [(.arg 0,.arg 1),(.arg 2,.arg 3)] p ![cj (0) (1) (-1),cj (-2) (3) (1),cj (1) (-1) (2),cj (2) (0) (-1)]) ⟨(1693453660970895234567421/1000000000000000000000000),(-504418588118565963700872/1000000000000000000000000),(-820114903010473030612575/1000000000000000000000000)⟩
#eval check "large logits" (normalizedMixtureCertificate (n := 4) [(.arg 0,.arg 1),(.arg 2,.arg 3)] p ![cj (1000) (1) (2),cj (-1000) (1) (1),cj (999) (2) (-1),cj (0) (-1) (0)]) ⟨(-1313261687518222834048995/1000000000000000000000000),(-268941421369995120748841/1000000000000000000000000),(-2389787669131496490290902/1000000000000000000000000)⟩
#eval check "negative logits" (normalizedMixtureCertificate (n := 4) [(.arg 0,.arg 1),(.arg 2,.arg 3)] p ![cj (-1000) (1) (-1),cj (2) (1) (1),cj (-1001) (-1) (3),cj (-1) (2) (4)]) ⟨(1704888240399586906305988/1000000000000000000000000),(1519896632777898683470888/1000000000000000000000000),(-718647242497975870535948/1000000000000000000000000)⟩
#eval check "duplicates" (normalizedMixtureCertificate (n := 4) [(.arg 0,.arg 1),(.arg 2,.arg 3),(.arg 0,.arg 1),(.arg 0,.arg 1)] p ![cj (1) (2) (3),cj (0) (1) (-2),cj (0) (-1) (2),cj (2) (-2) (1)]) ⟨(529385080265918787892513/1000000000000000000000000),(-1524506000792922362543118/1000000000000000000000000),(7162419363258500591453586/1000000000000000000000000)⟩
#eval check "shared operands" (normalizedMixtureCertificate (n := 3) [(.arg 0,.arg 1),(.arg 1,.arg 1),(.arg 0,.arg 2)] p ![cj (0) (1) (-1),cj (1) (3) (2),cj (2) (-1) (1)]) ⟨(1310550090126199992579504/1000000000000000000000000),(1003128633965305387076781/1000000000000000000000000),(7872425358395304910224606/1000000000000000000000000)⟩
#eval check "same density" (normalizedMixtureCertificate (n := 3) [(.arg 0,.arg 1),(.arg 2,.arg 1)] p ![cj (0) (1) (1),cj (-3) (4) (-2),cj (2) (-1) (3)]) ⟨(-3000000000000000000000000/1000000000000000000000000),(4000000000000000000000000/1000000000000000000000000),(-2000000000000000000000000/1000000000000000000000000)⟩
#eval check "equal weights" (normalizedMixtureCertificate (n := 3) [(.arg 0,.arg 1),(.arg 0,.arg 2)] p ![cj (0) (0) (0),cj (2) (2) (2),cj (-2) (-3) (1)]) ⟨(1325002747357864430937751/1000000000000000000000000),(1910068950189542209866034/1000000000000000000000000),(2423581445370186352512255/1000000000000000000000000)⟩
#eval check "five active" (normalizedMixtureCertificate (n := 10) [(.arg 0,.arg 1),(.arg 2,.arg 3),(.arg 4,.arg 5),(.arg 6,.arg 7),(.arg 8,.arg 9)] p ![cj (-2) (1) (-1),cj (-1) (-2) (0),cj (0) (3) (1),cj (1) (-4) (-1),cj (2) (5) (0),cj (3) (-6) (1),cj (4) (7) (-1),cj (5) (-8) (0),cj (6) (9) (1),cj (7) (-10) (-1)]) ⟨(6873117387856244368203043/1000000000000000000000000),(-9687418734410765574047128/1000000000000000000000000),(-1486704552068125537538642/1000000000000000000000000)⟩
#eval check "shifted active weights" (normalizedMixtureCertificate (n := 4) [(.arg 0,.arg 1),(.arg 2,.arg 3)] p ![cj (1000) (6) (-5),cj (-2) (3) (1),cj (1001) (4) (-2),cj (2) (0) (-1)]) ⟨(1693453660970895234567421/1000000000000000000000000),(-504418588118565963700872/1000000000000000000000000),(-820114903010473030612575/1000000000000000000000000)⟩
#eval reject "empty normalized mixture" (normalizedMixtureCertificate (n := 1) [] p ![cj 0 1 1])
