import StructuredWire
import Std.Data.String.ToInt

namespace AxiomADResearch.CoefficientBytecode

def addressLimit : Nat := 1000000
def literalLimit : Nat := 9007199254740991

/-- The compiler's portable coefficient subset, with checked signed numerator,
positive denominator and bounded data/parameter indices. This is the exact
rational meaning before any binary64 conversion. -/
structure Literal where
  num : Int
  den : Nat
  numBound : num.natAbs ≤ literalLimit
  denPositive : 0 < den
  denBound : den ≤ literalLimit

inductive Expr (d p : Nat) where
  | lit (v : Literal)
  | data (i : Fin d)
  | param (i : Fin p)
  | add (a b : Expr d p)
  | mul (a b : Expr d p)
  | neg (a : Expr d p)

def natField (s : String) : Option Nat := do
  let n ← s.toNat?
  if n ≤ addressLimit then some n else none

theorem nat_field_roundtrip (n : Nat) (h : n ≤ addressLimit) : natField n.repr = some n := by
  simp [natField,Nat.toNat?_repr,h]

def literalFields (a b : String) : Option Literal := do
  let x ← a.toInt?
  let y ← b.toNat?
  if hx : x.natAbs ≤ literalLimit then
    if hy : 0 < y then
      if hz : y ≤ literalLimit then some ⟨x,y,hx,hy,hz⟩ else none
    else none
  else none

theorem literal_roundtrip (v : Literal) : literalFields v.num.repr v.den.repr = some v := by
  cases v with
  | mk num den hn hp hd => simp [literalFields,Int.toInt?_repr,Nat.toNat?_repr,hn,hp,hd]

theorem zero_denominator (a b : String) (hz : b.toNat? = some 0) : literalFields a b = none := by
  cases h : a.toInt? <;> simp [literalFields,h,hz]

/-- Parse one already split colon-delimited token. The whole instruction's
ASCII lexing, token-length cap and machine conversion are separate obligations.
The stack order matches the native postfix decoder. -/
def step (d p : Nat) (stack : List (Expr d p)) (fields : List String) : Option (List (Expr d p)) := do
  match fields with
  | ["l",a,b] => pure (.lit (← literalFields a b) :: stack)
  | ["d",i] =>
    let j ← natField i
    if h : j < d then pure (.data ⟨j,h⟩ :: stack) else none
  | ["p",i] =>
    let j ← natField i
    if h : j < p then pure (.param ⟨j,h⟩ :: stack) else none
  | ["+"] => match stack with | b::a::rest => some (.add a b::rest) | _ => none
  | ["*"] => match stack with | b::a::rest => some (.mul a b::rest) | _ => none
  | ["~"] => match stack with | a::rest => some (.neg a::rest) | _ => none
  | _ => none

def emit : Expr d p → List (List String)
  | .lit v => [["l",v.num.repr,v.den.repr]]
  | .data i => [["d",i.val.repr]]
  | .param i => [["p",i.val.repr]]
  | .add a b => emit a ++ emit b ++ [["+"]]
  | .mul a b => emit a ++ emit b ++ [["*"]]
  | .neg a => emit a ++ [["~"]]

def parse (d p : Nat) (tokens : List (List String)) (stack : List (Expr d p)) : Option (List (Expr d p)) :=
  tokens.foldlM (step d p) stack

theorem parse_append (d p : Nat) (a b : List (List String)) (s : List (Expr d p)) :
    parse d p (a++b) s = (parse d p a s).bind (parse d p b) := by
  unfold parse
  rw [List.foldlM_append]
  rfl

theorem emit_push (e : Expr d p) (hd : d ≤ addressLimit) (hp : p ≤ addressLimit)
    (stack : List (Expr d p)) : parse d p (emit e) stack = some (e::stack) := by
  induction e generalizing stack with
  | lit v => simp [emit,parse,step,literal_roundtrip]
  | data i =>
    have h := nat_field_roundtrip i.val (i.isLt.le.trans hd)
    simp [emit,parse,step,h,i.isLt]
  | param i =>
    have h := nat_field_roundtrip i.val (i.isLt.le.trans hp)
    simp [emit,parse,step,h,i.isLt]
  | add a b ha hb =>
    simp only [emit,parse_append,ha,Option.bind_some,hb]
    rfl
  | mul a b ha hb =>
    simp only [emit,parse_append,ha,Option.bind_some,hb]
    rfl
  | neg a ha =>
    simp only [emit,parse_append,ha,Option.bind_some]
    rfl

def decode (d p : Nat) (tokens : List (List String)) : Option (Expr d p) := do
  if tokens.length > 256 then none else
    match ← parse d p tokens [] with
    | [e] => some e
    | _ => none

theorem decode_roundtrip (e : Expr d p) (hd : d ≤ addressLimit) (hp : p ≤ addressLimit)
    (h : (emit e).length ≤ 256) : decode d p (emit e) = some e := by
  simp [decode,not_lt.mpr h,emit_push e hd hp []]

theorem decode_empty (d p : Nat) : decode d p [] = none := rfl

theorem add_underflow (d p : Nat) (e : Expr d p) : step d p [e] ["+"] = none := rfl

theorem invalid_data (d p : Nat) (i : Nat) (h : d ≤ i) (hi : i ≤ addressLimit)
    (s : List (Expr d p)) : step d p s ["d",i.repr] = none := by
  simp [step,nat_field_roundtrip i hi,not_lt.mpr h]

def eval (x : Fin d → ℚ) (y : Fin p → ℚ) : Expr d p → ℚ
  | .lit v => (v.num : ℚ)/(v.den : ℚ)
  | .data i => x i
  | .param i => y i
  | .add a b => eval x y a + eval x y b
  | .mul a b => eval x y a * eval x y b
  | .neg a => -eval x y a

theorem decode_eval (e : Expr d p) (hd : d ≤ addressLimit) (hp : p ≤ addressLimit)
    (h : (emit e).length ≤ 256) (x : Fin d → ℚ) (y : Fin p → ℚ) :
    (decode d p (emit e)).map (eval x y) = some (eval x y e) := by
  rw [decode_roundtrip e hd hp h]
  rfl

end AxiomADResearch.CoefficientBytecode
