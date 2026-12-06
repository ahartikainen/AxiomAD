import AxiomAD.GraphEdit

/-! Parameterized mathematical families. Recognition is heuristic; the
actual graph emitted by a recognizer must pass the independent certificate
checker. Generic theorems below describe the underlying reformulations. -/
namespace AxiomAD

namespace Shared
variable {R : Type} [Lean.Grind.CommRing R]

def sum : List R → R
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (a b : List R) : sum (a++b) = sum a + sum b := by
  induction a with
  | nil => simp [sum]; grind
  | cons x xs ih => simp [sum,ih]; grind

def exceptSum : List R → Nat → R
  | [], _ => 0
  | _ :: xs, 0 => sum xs
  | x :: xs, n+1 => x + exceptSum xs n

theorem exceptSum_sound (xs : List R) (i : Nat) :
    exceptSum xs i = sum xs - xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp [exceptSum,sum]; grind
  | cons x xs ih => cases i <;> simp [exceptSum,sum,ih,List.getD] <;> grind

/-- The scan carries the common prefixSums instead of repeatedly summing windows. -/
def prefixFrom (s : R) : List R → List R
  | [] => [s]
  | x :: xs => s :: prefixFrom (s+x) xs

theorem prefixFrom_get (s : R) (xs : List R) (n : Nat) (h : n ≤ xs.length) :
    (prefixFrom s xs).getD n 0 = s + sum (xs.take n) := by
  induction xs generalizing s n with
  | nil => have hn : n = 0 := by simpa using h
           subst n; simp [prefixFrom,sum]; grind
  | cons x xs ih =>
    cases n with
    | zero => simp [prefixFrom,sum,List.getD]; grind
    | succ n =>
      have hn : n ≤ xs.length := by simpa using h
      change (prefixFrom (s+x) xs).getD n 0 = s + sum (x :: xs.take n)
      rw [ih (s+x) n hn]; simp [sum]; grind

def prefixSums (xs : List R) : List R := prefixFrom 0 xs

theorem prefix_get (xs : List R) (n : Nat) (h : n ≤ xs.length) :
    (prefixSums xs).getD n 0 = sum (xs.take n) := by
  rw [prefixSums,prefixFrom_get 0 xs n h]; grind

theorem interval_reconstruct (xs : List R) (a len : Nat) (h : a+len ≤ xs.length) :
    (prefixSums xs).getD (a+len) 0 - (prefixSums xs).getD a 0 = sum ((xs.drop a).take len) := by
  rw [prefix_get xs (a+len) h,prefix_get xs a (by omega),List.take_add,sum_append]
  grind

/-- An associative affine update: a sequential recurrence can be represented
by a balanced composition tree or parallel prefixSums network. -/
structure Affine (R : Type) where
  slope : R
  offset : R
  deriving Repr, DecidableEq

def Affine.apply (a : Affine R) (x : R) : R := a.slope*x+a.offset

def Affine.compose (b a : Affine R) : Affine R :=
  ⟨b.slope*a.slope,b.slope*a.offset+b.offset⟩

theorem Affine.apply_compose (a b : Affine R) (x : R) :
    (b.compose a).apply x = b.apply (a.apply x) := by
  simp [Affine.compose,Affine.apply]; grind

theorem Affine.compose_assoc (a b c : Affine R) :
    c.compose (b.compose a) = (c.compose b).compose a := by
  cases a; cases b; cases c; simp [Affine.compose]; grind

end Shared

namespace Row
variable {R : Type} [Lean.Grind.CommRing R]

def compose (r : Row R) (c : Nat → Row R) : Row R :=
  r.flatMap (fun (i,a) => Row.scale a (c i))

theorem apply_compose (x : Env R) (r : Row R) (c : Nat → Row R) :
    apply x (compose r c) = apply (fun i => apply x (c i)) r := by
  induction r with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i,a⟩
    change apply x (scale a (c i) ++ compose ps c) = _
    rw [apply_append,apply_scale,ih]; rfl

/-- A = B C + R: arbitrary shared factor plus residual. No rank or sparsity
assumption is needed for correctness; those properties affect the cost. -/
def factored (x : Env R) (b residual : Row R) (c : Nat → Row R) : R :=
  apply (fun i => apply x (c i)) b + apply x residual

theorem factored_sound (x : Env R) (b residual : Row R) (c : Nat → Row R) :
    factored x b residual c = apply x (compose b c ++ residual) := by
  simp [factored,apply_append,apply_compose]

end Row

namespace Families

/-- Canonical coefficient representation, with a majority-vote common part.
In all-except-one sums (n >= 3), this discovers the complete shared sum.
A term absent from an output is handled by a signed residual correction. -/
def commonBase (ps : List Polynomial) : Polynomial := Id.run do
  let mut counts : Std.HashMap (Monomial × Int) Nat := {}
  for p in ps do
    for t in p do counts := counts.insert t (counts.getD t 0 + 1)
  let mut base : Polynomial := []
  for ((m,c),n) in counts.toList do
    if 2*n > ps.length then base := Polynomial.insert m c base
  return base

def polynomialGraph (inputs : Nat) (ps : List Polynomial) : Graph := Id.run do
  let mut b : GraphBuilder := {inputCount := inputs}
  let mut outputs := #[]
  for p in ps do
    let (i,b') := b.emitPolynomial p
    b := b'
    outputs := outputs.push i
  return b.finish outputs

/-- Horner-style introduction of a shared variable factor. Select the variable
appearing in the largest number of distinct monomials, split the polynomial,
and recursively factor both parts. Fuel prevents pathological expansion. -/
def factorVariable (p : Polynomial) : Option Nat := Id.run do
  let mut counts : Std.HashMap Nat Nat := {}
  for (m,_) in p do
    for i in m.eraseDups do counts := counts.insert i (counts.getD i 0 + 1)
  let best : Nat × Nat := counts.toList.foldl (fun (i,n) (j,k) =>
    if k > n || (k == n && j < i) then (j,k) else (i,n)) (0,0)
  return if best.2 ≥ 2 then some best.1 else none

def emitFactored (fuel : Nat) (b : GraphBuilder) (p : Polynomial) : Nat × GraphBuilder :=
  match fuel with
  | 0 => b.emitPolynomial p
  | fuel+1 => Id.run do
    let some i := factorVariable p | return b.emitPolynomial p
    let (active,rest) := p.partition (fun t => t.1.contains i)
    let reduced := active.foldl (fun a (m,c) => Polynomial.insert (m.erase i) c a) []
    let (v,b') := emitFactored fuel b reduced
    let (w,b'') := if reduced == Polynomial.constant 1 then (i,b') else b'.emit (.mul i v)
    if rest.isEmpty then return (w,b'')
    let (r,b''') := emitFactored fuel b'' rest
    return b'''.emit (.add w r)

def factoredGraph (inputs : Nat) (ps : List Polynomial) : Graph := Id.run do
  let mut b : GraphBuilder := {inputCount := inputs}
  let mut outputs := #[]
  for p in ps do
    let (i,b') := emitFactored 32 b p
    b := b'
    outputs := outputs.push i
  return (GraphEdit.prune (b.finish outputs)).getD (b.finish outputs)

def sharedGraph (inputs : Nat) (ps : List Polynomial) : Option Graph := Id.run do
  let base := commonBase ps
  if base.isEmpty || ps.length < 2 then return none
  let (s,b₀) := GraphBuilder.emitPolynomial {inputCount := inputs} base
  let mut b := b₀
  let mut outputs := #[]
  for p in ps do
    let residual := Polynomial.add p (Polynomial.neg base)
    if residual.isEmpty then outputs := outputs.push s
    else
      let (r,b') := b.emitPolynomial residual
      let (j,b'') := b'.emit (.add s r)
      b := b''
      outputs := outputs.push j
  return some (b.finish outputs)

/-- Recognize integer-scaled common polynomials. Divide the first nonzero
output by its coefficient gcd to recover a primitive shared factor. -/
def scaledGraph (inputs : Nat) (ps : List Polynomial) : Option Graph := Id.run do
  if ps.length < 2 then return none
  let some pivot := ps.find? (fun p => !p.isEmpty) | return none
  let divisor := pivot.foldl (fun g t => Nat.gcd g t.2.natAbs) 0
  if divisor = 0 then return none
  let base := pivot.map (fun (m,c) => (m,c / Int.ofNat divisor))
  let (mon,c) := base.head!
  if c = 0 then return none
  let (s,b₀) := GraphBuilder.emitPolynomial {inputCount := inputs} base
  let mut b := b₀
  let mut outputs := #[]
  for p in ps do
    let k := ((p.find? (fun t => t.1 == mon)).map Prod.snd).getD 0 / c
    if Polynomial.scaleMonomial [] k base != p then return none
    if k = 1 then outputs := outputs.push s
    else if k = 0 then
      let (j,b') := b.emit (.lit 0)
      b := b'
      outputs := outputs.push j
    else if k = -1 then
      let (j,b') := b.emit (.neg s)
      b := b'
      outputs := outputs.push j
    else
      let (r,b') := b.emit (.lit k)
      let (j,b'') := b'.emit (.mul s r)
      b := b''
      outputs := outputs.push j
  return some (b.finish outputs)

/-- Recognize a contiguous interval of input registers with coefficient one. -/
def interval (p : Polynomial) : Option (Nat × Nat) := do
  let (m,c) ← p.head?
  let [a] := m | none
  if c != 1 then none else
    if p == (List.range p.length).map (fun i => ([a+i],(1 : Int))) then
      some (a,a+p.length) else none

def prefixGraph (inputs : Nat) (ps : List Polynomial) : Option Graph := Id.run do
  if ps.length < 2 then return none
  let some intervals := ps.mapM interval | return none
  let maxEnd := intervals.foldl (fun n p => max n p.2) 0
  if maxEnd > inputs || maxEnd = 0 then return none
  let mut b : GraphBuilder := {inputCount := inputs}
  let (zreg,b₀) := b.emit (.lit 0)
  b := b₀
  let mut prefixSums := #[zreg,0]
  for i in [1:maxEnd] do
    let (j,b') := b.emit (.add prefixSums[i]! i)
    b := b'
    prefixSums := prefixSums.push j
  let mut outputs := #[]
  for (a,e) in intervals do
    if a = 0 then outputs := outputs.push prefixSums[e]!
    else
      let (j,b') := b.emit (.neg prefixSums[a]!)
      let (k,b'') := b'.emit (.add prefixSums[e]! j)
      b := b''
      outputs := outputs.push k
  return GraphEdit.prune (b.finish outputs)

/-- Whole-graph candidates. Rebuilding from polynomial signatures can reveal
balanced sums and new common terms, even when the original syntax hid them. -/
def candidates (inputs : Nat) (ps : List Polynomial) : List (String × Graph) :=
  [("balanced-polynomial",some (polynomialGraph inputs ps)),
   ("factored-polynomial",some (factoredGraph inputs ps)),
   ("shared-plus-residual",sharedGraph inputs ps),
   ("scaled-shared-factor",scaledGraph inputs ps),
   ("prefix-intervals",prefixGraph inputs ps)].filterMap (fun (name,g) => g.map (name,·))

end Families
end AxiomAD
