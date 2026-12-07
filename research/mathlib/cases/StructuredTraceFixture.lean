module
public import StructuredGraphReference

@[expose] public section

namespace AxiomADResearch.StructuredTraceFixture
open NativeGraphJets StructuredGraphReference NativeUnaryAdmission

/-- The two specific mathematical graphs in the native diagnostic example.
    These are independently specified, not extracted from native derivatives.
    Variables 0..2 are parameters, 3..4 inputs, 5..7 reverse seeds. -/
def lowerOutput : Expr 8 :=
  let p : Fin 3 → Expr 8 := fun i => .var ⟨i.val,by omega⟩
  let x : Fin 2 → Expr 8 := fun i => .var ⟨3+i.val,by omega⟩
  let mat : Fin 2 → Fin 2 → Expr 8 := fun i j =>
    if i = 0 then (if j = 0 then p 0 else .const (1/2)) else (if j = 0 then p 1 else p 2)
  let y := linear mat x
  let g : Fin 3 → Expr 8 := gather (fun i : Fin 3 => if i = 1 then 1 else 0) y
  let s : Fin 2 → Expr 8 := scatter (fun i : Fin 3 => if i = 1 then 0 else 1) g
  let z0 := solveRow (p 0) (s 0) []
  let z1 := solveRow (p 2) (s 1) [.mul (p 1) z0]
  let f := fun z => Expr.unary .square (.add (.unary .sigmoid z) z)
  sumExpr [f z0,f z1]

def upperOutput : List (Expr 8) :=
  let z1 := solveRow (.var 2) (.var 4) []
  let z0 := solveRow (.var 0) (.var 3) [.mul (.var 1) z1]
  let u := Expr.unary .softplus z1
  [u,.unary .softplus z0,u]

def outputs (upper : Bool) : List (Expr 8) := if upper then upperOutput else [lowerOutput]

def weights : List (Expr 8) := [.var 5,.var 6,.var 7]

def checkRow (upper gradientOnly : Bool) (q x dq dx w dw y j g h ig ih : List Nat) : Bool := Id.run do
  let width := if upper then 3 else 1
  if q.length != 3 || x.length != 2 || dq.length != 3 || dx.length != 2 || w.length != width ||
    dw.length != width || y.length != width || j.length != width || g.length != 3 then return false
  if gradientOnly then
    if upper || !h.isEmpty || !ig.isEmpty || !ih.isEmpty || w != [4607182418800017408] ||
      dw != [0] || dq != [0,0,0] || dx != [0,0] || j != [0] then return false
  else if h.length != 3 || ig.length != 2 || ih.length != 2 then return false
  let some base := (q++x++w++(if upper then [] else [0,0])).mapM decodeWord | return false
  let some direction := (dq++dx++dw++(if upper then [] else [0,0])).mapM decodeWord | return false
  let a : Fin 8 → ℚ := fun i => base[i.val]!
  let d : Fin 8 → ℚ := fun i => direction[i.val]!
  let es := outputs upper
  let atol : ℚ := 1/10^12
  let rtol : ℚ := 1/10^11
  for ((e,v),dv) in (es.zip y).zip j do
    if !checkValue e a d 28 v dv atol rtol then return false
  let f := weighted (es.zip weights)
  for i in [:if gradientOnly then 3 else 5] do
    let probe : Fin 8 → ℚ := fun k => if k.val = i then 1 else 0
    let gs := g++ig
    let hs := if gradientOnly then [0,0,0] else h++ih
    if !checkPull f a d probe 28 gs[i]! hs[i]! atol rtol then return false
  return true

end AxiomADResearch.StructuredTraceFixture
