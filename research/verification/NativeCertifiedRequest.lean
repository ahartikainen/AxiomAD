import NativeOutputBudget

/-! Versioned public arithmetic request and its exact raw-word binding.
The candidate trace cannot supply shapes, active lanes, literals, input or
direction words, requested output, tolerance or observed result words. -/
namespace AxiomADResearch.NativeCertifiedRequest
open Aeneas Aeneas.Std native_guards NativeArithmeticTrace NativeTraceBinding
  NativeScalarGraphReal NativeScalarGraphCompiler NativeScalarSweepBudget NativeScalarDAG
  NativeShapedNormalize NativeShapedTape NativeOutputBudget

structure GroupSpec where
  shape : Nat
  words : List U64
  active : Bool
  direction : List U64

structure PublicRequest where
  inputs : List GroupSpec
  literals : List GroupSpec
  ops : List (List Nat)
  output : Nat
  reuse : Bool
  toleranceNum : Nat
  toleranceDen : Nat

structure Packet where
  request : PublicRequest
  observed : List U64

-- All fields are unsigned decimal integers on the external wire. The
-- canonical core codec operates on Nat lists; text/IO is a separate boundary.
def asSlice {T : Type} (xs : List T) : Option (Slice T) :=
  if h : xs.length ≤ Usize.max then some (Slice.from xs h) else none

def asWord (n : Nat) : Option U64 :=
  if h : n < 2^UScalarTy.U64.numBits then some (U64.ofNatCore n h) else none

def asIndex (n : Nat) : Option Usize :=
  if h : n < 2^UScalarTy.Usize.numBits then some (Usize.ofNatCore n h) else none

def asOp (n : Nat) : Option U8 :=
  if h : n < 2^UScalarTy.U8.numBits then some (U8.ofNatCore n h) else none

def asRow (r : CodeRow) : Option ArithmeticTraceRow := do
  let op ← asOp r.op
  let a ← asIndex r.a
  let b ← asIndex r.b
  let c ← asIndex r.c
  pure ⟨op,a,b,c⟩

def parseRow (n : Nat) (r : CodeRow) : Option (Row n) :=
  if ho : r.op < 9 then if ha : r.a < n then if hb : r.b < n then if hc : r.c < n then
    some ⟨⟨r.op,ho⟩,⟨r.a,ha⟩,⟨r.b,hb⟩,⟨r.c,hc⟩⟩
  else none else none else none else none

def parseTape (n : Nat) (rs : Code) : Option (Sigma (Tape n)) :=
  match rs with
  | [] => some ⟨n,.done⟩
  | r::rest => do
    let row ← parseRow n r
    let tail ← parseTape (n+1) rest
    pure ⟨tail.1,.step row tail.2⟩

def GroupSpec.valid (g : GroupSpec) : Bool :=
  (g.shape == 0 && g.words.length == 1 || g.shape == 1 && g.words.length > 0) &&
  (if g.active then g.direction.length == g.words.length else g.direction.isEmpty)

def GroupSpec.code (g : GroupSpec) : List Nat :=
  [g.shape,g.words.length,if g.active then 1 else 0] ++
    g.words.map (·.val) ++ g.direction.map (·.val)

def PublicRequest.groups (r : PublicRequest) := r.inputs ++ r.literals

def PublicRequest.flat (r : PublicRequest) := r.groups.flatMap (·.words)

def PublicRequest.directions (r : PublicRequest) :=
  r.groups.flatMap fun g => if g.active then g.direction else List.replicate g.words.length 0#u64

def PublicRequest.tolerance (r : PublicRequest) : ℚ := (r.toleranceNum : ℚ)/r.toleranceDen

def activeSlots (start : Nat) (gs : List GroupSpec) : List Nat :=
  match gs with
  | [] => []
  | g::rest => (if g.active then (List.range g.words.length).map (start+·) else []) ++ activeSlots (start+g.words.length) rest

def PublicRequest.projection (r : PublicRequest) : List Nat :=
  let a := activeSlots 0 r.inputs
  [0] ++ a.map (2+·) ++ a.map (fun j => 2+(r.flat.length+3)+j)

def encode (p : Packet) : List Nat :=
  let r := p.request
  [1,r.inputs.length,r.literals.length,r.ops.length,r.output,if r.reuse then 1 else 0,
    r.toleranceNum,r.toleranceDen] ++ r.groups.flatMap GroupSpec.code ++ r.ops.flatten ++
    [p.observed.length] ++ p.observed.map (·.val)

def takeExact (n : Nat) (xs : List Nat) : Option (List Nat × List Nat) :=
  if n ≤ xs.length then some (xs.take n,xs.drop n) else none

def readGroup (xs : List Nat) : Option (GroupSpec × List Nat) := do
  match xs with
  | s::n::a::rest =>
    if n == 0 || n > 24 || a > 1 then none else
      let (ws,tail) ← takeExact n rest
      let (ds,tail) ← takeExact (if a == 1 then n else 0) tail
      let words ← ws.mapM asWord
      let directions ← ds.mapM asWord
      let g : GroupSpec := ⟨s,words,a == 1,directions⟩
      if g.valid then some (g,tail) else none
  | _ => none

def readGroups : Nat → List Nat → Option (List GroupSpec × List Nat)
  | 0,xs => some ([],xs)
  | n+1,xs => do
    let (g,tail) ← readGroup xs
    let (gs,rest) ← readGroups n tail
    some (g::gs,rest)

def readOps : Nat → List Nat → Option (List (List Nat) × List Nat)
  | 0,xs => some ([],xs)
  | n+1,a::b::c::xs => do
    let (rs,tail) ← readOps n xs
    some ([a,b,c]::rs,tail)
  | _+1,_ => none

def decodeUnchecked (xs : List Nat) : Option Packet := do
  match xs with
  | 1::ni::nl::no::o::reuse::tn::td::rest =>
    if ni+nl > 24 || no > 12 || reuse > 1 || td == 0 then none else
      let (inputs,rest) ← readGroups ni rest
      let (literals,rest) ← readGroups nl rest
      let (ops,rest) ← readOps no rest
      match rest with
      | n::ws =>
        if ws.length != n || n > 49 then none else
          let observed ← ws.mapM asWord
          some ⟨⟨inputs,literals,ops,o,reuse == 1,tn,td⟩,observed⟩
      | _ => none
  | _ => none

/-- Canonical equality rejects trailing fields, ambiguous group layouts,
    truncated words and any alternate representation of a parsed packet. -/
def decode (xs : List Nat) : Option Packet := do
  let p ← decodeUnchecked xs
  if encode p = xs then some p else none

theorem decode_exact (xs : List Nat) (p : Packet) (h : decode xs = some p) : encode p = xs := by
  unfold decode at h
  cases hp : decodeUnchecked xs with
  | none => simp [hp] at h
  | some q =>
    rw [hp] at h
    change (if encode q = xs then some q else none) = some p at h
    split at h
    next he => cases h; exact he
    next _ => contradiction

theorem decode_unique (xs ys : List Nat) (p : Packet)
    (hx : decode xs = some p) (hy : decode ys = some p) : xs = ys :=
  (decode_exact xs p hx).symm.trans (decode_exact ys p hy)

def groupSlots (k start : Nat) (gs : List GroupSpec) : Option (List (NativeShapedNormalize.Group (Fin k))) :=
  match gs with
  | [] => some []
  | g::rest => do
    let lanes ← (List.range g.words.length).mapM fun j =>
      if h : start+j < k then some (⟨start+j,h⟩ : Fin k) else none
    let tail ← groupSlots k (start+g.words.length) rest
    return ⟨if g.shape == 0 then .scalar else .vector g.words.length,lanes⟩::tail

def parseOp : List Nat → Option Op
  | [0,a,0] => some (.literal a)
  | [1,a,b] => some (.binary .add a b)
  | [2,a,b] => some (.binary .sub a b)
  | [3,a,b] => some (.binary .mul a b)
  | [4,a,b] => some (.scale a b)
  | [5,a,0] => some (.sum a)
  | [6,a,0] => some (.special .neg a)
  | [7,a,0] => some (.special .square a)
  | [8,a,0] => some (.special .reciprocal a)
  | [9,a,0] => some (.special .divide a)
  | [10,a,0] => some (.special .sqrt a)
  | [11,a,0] => some (.special .fma a)
  | _ => none

def opCode : Op → List Nat
  | .literal a => [0,a,0]
  | .binary .add a b => [1,a,b]
  | .binary .sub a b => [2,a,b]
  | .binary .mul a b => [3,a,b]
  | .scale a b => [4,a,b]
  | .sum a => [5,a,0]
  | .special .neg a => [6,a,0]
  | .special .square a => [7,a,0]
  | .special .reciprocal a => [8,a,0]
  | .special .divide a => [9,a,0]
  | .special .sqrt a => [10,a,0]
  | .special .fma a => [11,a,0]

def groupCode (g : NativeShapedNormalize.Group (Fin k)) : Nat × Nat × List Nat :=
  (match g.shape with | .scalar => 0 | .vector _ => 1, g.shape.width, g.lanes.map Fin.val)

def groupCodes (start : Nat) (gs : List GroupSpec) : List (Nat × Nat × List Nat) :=
  match gs with
  | [] => []
  | g::rest => (g.shape,g.words.length,(List.range g.words.length).map (start+·)) :: groupCodes (start+g.words.length) rest

structure Prepared (k : Nat) where
  m : Nat
  model : Request k
  tape : Tape (k+3) m
  output : Fin m
  inputs : Words
  directions : Words
  coordinates : List (Coordinate k)

/-- Independently stated public binding, including exact literal words, all
    inactive directions and active gradient/HVP order. No candidate data. -/
def Bound (r : PublicRequest) (p : Prepared r.flat.length) : Prop :=
  p.model.inputs.map groupCode = groupCodes 0 r.inputs ∧
  p.model.literals.map groupCode = groupCodes (r.inputs.flatMap (·.words)).length r.literals ∧
  p.model.ops.map opCode = r.ops ∧ p.model.output = r.output ∧
  p.inputs.val = r.flat ++ List.ofFn constantWord ∧
  p.directions.val = r.directions ++ [0#u64,0#u64,0#u64] ∧
  p.coordinates.map Coordinate.index = r.projection

instance (r : PublicRequest) (p : Prepared r.flat.length) : Decidable (Bound r p) := by
  unfold Bound
  infer_instance

def prepareUnchecked (r : PublicRequest) : Option (Prepared r.flat.length) := do
  let k := r.flat.length
  if k == 0 || k > 24 || r.ops.length > 12 || r.toleranceDen == 0 ||
    !r.groups.all GroupSpec.valid || r.literals.any (·.active) then none else
    let ig ← groupSlots k 0 r.inputs
    let lg ← groupSlots k (r.inputs.flatMap (·.words)).length r.literals
    let ops ← r.ops.mapM parseOp
    let req : Request k := ⟨ig,lg,ops,r.output⟩
    let (rs,o) ← normalizedCode req
    if rs.length > 128 then none else
      let t ← parseTape (k+3) rs
      if h : o < t.1 then
        let inputs ← asSlice (r.flat ++ List.ofFn constantWord)
        let dirs ← asSlice (r.directions ++ [0#u64,0#u64,0#u64])
        let active ← (activeSlots 0 r.inputs).mapM fun j => if hj : j < k then some (⟨j,hj⟩ : Fin k) else none
        let coordinates := [Coordinate.value] ++ active.map Coordinate.gradient ++ active.map Coordinate.hvp
        some ⟨t.1,req,t.2,⟨o,h⟩,inputs,dirs,coordinates⟩
      else none

def prepare (r : PublicRequest) : Option (Prepared r.flat.length) := do
  let p ← prepareUnchecked r
  if Bound r p then some p else none

theorem prepare_bound (r : PublicRequest) (p : Prepared r.flat.length) (h : prepare r = some p) : Bound r p := by
  unfold prepare at h
  cases hp : prepareUnchecked r with
  | none => simp [hp] at h
  | some q =>
    rw [hp] at h
    change (if Bound r q then some q else none) = some p at h
    split at h
    next he => cases h; exact he
    next _ => contradiction

theorem bound_coordinates (r : PublicRequest) (p : Prepared r.flat.length) (h : Bound r p) :
    p.coordinates.length = r.projection.length := by
  have he := congrArg List.length h.2.2.2.2.2.2
  simpa using he

theorem coordinate_index_injective (c d : Coordinate k) (h : c.index = d.index) : c = d := by
  cases c <;> cases d <;> simp [Coordinate.index] at h ⊢ <;> omega

end AxiomADResearch.NativeCertifiedRequest
