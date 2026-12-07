import IndexedOperators

namespace AxiomADResearch.V3IndexedWire
open IndexedOperators (index decodeIndices indices_roundtrip index_roundtrip)

/-- Relative register reference, with width determined by the current logical
    wire stack. `copy` is represented logically; the Rust physical alias map
    and cumulative allocation budget remain separate refinement obligations. -/
abbrev Ref (Γ : List Nat) := Fin Γ.length
def width (r : Ref Γ) : Nat := Γ.get r

inductive Op (Γ : List Nat) : Nat → Type where
  | copy (r : Ref Γ) : Op Γ (width r)
  | sum (r : Ref Γ) : Op Γ 1
  | add (r s : Ref Γ) (h : width r = width s) : Op Γ (width r)
  | mul (r s : Ref Γ) (h : width r = width s) : Op Γ (width r)
  | gather (r : Ref Γ) (ix : List (Fin (width r))) : Op Γ ix.length
  | broadcast (r : Ref Γ) (h : width r = 1) (n : Nat) : Op Γ n
  | scatter (r : Ref Γ) (n : Nat) (ix : List (Fin n)) (h : ix.length = width r) : Op Γ n

def nat (s : String) : Option Nat := do
  let n ← s.toNat?
  if n ≤ 1000000 then some n else none

theorem nat_roundtrip (n : Nat) (h : n ≤ 1000000) : nat n.repr = some n := by
  simp [nat,Nat.toNat?_repr,h]

/-- The nonmatrix indexed subset of the V3 token grammar. All lookups are
    checked before typed instructions are constructed. -/
def parse (Γ : List Nat) : List String → Option (Sigma (Op Γ))
  | ["copy",s] => do
    let r ← index Γ.length s
    pure ⟨width r,.copy r⟩
  | ["sum",s] => do
    let r ← index Γ.length s
    pure ⟨1,.sum r⟩
  | ["add",s,t] => do
    let r ← index Γ.length s
    let q ← index Γ.length t
    if h : width r = width q then pure ⟨width r,.add r q h⟩ else none
  | ["mul",s,t] => do
    let r ← index Γ.length s
    let q ← index Γ.length t
    if h : width r = width q then pure ⟨width r,.mul r q h⟩ else none
  | "gather"::s::ss => do
    let r ← index Γ.length s
    let ix ← decodeIndices (width r) ss
    pure ⟨ix.length,.gather r ix⟩
  | ["broadcast",s,k] => do
    let r ← index Γ.length s
    let n ← nat k
    if h : width r = 1 then pure ⟨n,.broadcast r h n⟩ else none
  | "scatter"::s::k::ss => do
    let r ← index Γ.length s
    let n ← nat k
    let ix ← decodeIndices n ss
    if h : ix.length = width r then pure ⟨n,.scatter r n ix h⟩ else none
  | _ => none

/-- Corresponding raw-token serialization for the subset. -/
def emit : Op Γ n → List String
  | .copy r => ["copy",r.val.repr]
  | .sum r => ["sum",r.val.repr]
  | .add r s _ => ["add",r.val.repr,s.val.repr]
  | .mul r s _ => ["mul",r.val.repr,s.val.repr]
  | .gather r ix => "gather"::r.val.repr::ix.map (fun i => i.val.repr)
  | .broadcast r _ k => ["broadcast",r.val.repr,k.repr]
  | .scatter r k ix _ => "scatter"::r.val.repr::k.repr::ix.map (fun i => i.val.repr)

def Bounded (Γ : List Nat) : Prop := Γ.length ≤ 1000000 ∧ ∀ n ∈ Γ, n ≤ 1000000

private theorem width_bound (h : Bounded Γ) (r : Ref Γ) : width r ≤ 1000000 :=
  h.2 _ (List.get_mem Γ r)

/-- Exact token roundtrip, for all constructors within V3's natural field
    bounds. This includes duplicate gather/scatter destinations. -/
theorem roundtrip (o : Op Γ n) (h : Bounded Γ) (hn : n ≤ 1000000) :
    parse Γ (emit o) = some ⟨n,o⟩ := by
  have hr (r : Ref Γ) : index Γ.length r.val.repr = some r :=
    index_roundtrip r (r.isLt.le.trans h.1)
  cases o with
  | copy r => simp [emit,parse,hr]
  | sum r => simp [emit,parse,hr]
  | add r s he => simp [emit,parse,hr,he]
  | mul r s he => simp [emit,parse,hr,he]
  | gather r ix =>
    have hi := indices_roundtrip ix (fun i _ => i.isLt.le.trans (width_bound h r))
    simp [emit,parse,hr,hi]
  | broadcast r he => simp [emit,parse,hr,he,nat_roundtrip n hn]
  | scatter r _ ix he =>
    have hi := indices_roundtrip ix (fun i _ => i.isLt.le.trans hn)
    simp [emit,parse,hr,hi,he,nat_roundtrip n hn]

theorem bad_broadcast (r : Ref Γ) (hr : r.val ≤ 1000000) (k : Nat) (hk : k ≤ 1000000)
    (h : width r ≠ 1) : parse Γ ["broadcast",r.val.repr,k.repr] = none := by
  simp [parse,index_roundtrip r hr,nat_roundtrip k hk,h]

theorem bad_mul (r s : Ref Γ) (hr : r.val ≤ 1000000) (hs : s.val ≤ 1000000)
    (h : width r ≠ width s) : parse Γ ["mul",r.val.repr,s.val.repr] = none := by
  simp [parse,index_roundtrip r hr,index_roundtrip s hs,h]

/-- A whole logical program must have exactly one final output. Construction
    guarantees no forward reference at any instruction. -/
inductive Program : List Nat → Nat → Type where
  | output (r : Ref Γ) : Program Γ (width r)
  | bind (o : Op Γ m) (p : Program (m::Γ) n) : Program Γ n

def read (Γ : List Nat) : List (List String) → Option (Sigma (Program Γ))
  | [["output",s]] => do
    let r ← index Γ.length s
    pure ⟨width r,.output r⟩
  | ts::rest => do
    let ⟨m,o⟩ ← parse Γ ts
    let ⟨n,p⟩ ← read (m::Γ) rest
    pure ⟨n,.bind o p⟩
  | [] => none

def write : Program Γ n → List (List String)
  | .output r => [["output",r.val.repr]]
  | .bind o p => emit o :: write p

def Valid : Program Γ n → Prop
  | .output r => r.val ≤ 1000000
  | .bind (m := m) _ p => Bounded Γ ∧ m ≤ 1000000 ∧ Valid p

/-- Need to show the bind encoding cannot be misread as a final output. -/
theorem write_roundtrip (p : Program Γ n) (h : Valid p) : read Γ (write p) = some ⟨n,p⟩ := by
  induction p with
  | output r =>
    change r.val ≤ 1000000 at h
    simp [write,read,index_roundtrip r h]
  | bind o p ih =>
    obtain ⟨hb,hm,hp⟩ := h
    have ho := roundtrip o hb hm
    have ht := ih hp
    cases o <;> simp only [write,emit] at ho ⊢ <;> simp [read,ho,ht]

theorem no_output (Γ : List Nat) : read Γ [] = none := rfl

theorem trailing_output (Γ : List Nat) (s : String) (ts : List String) (rest : List (List String)) :
    read Γ (["output",s]::ts::rest) = none := by rfl

end AxiomADResearch.V3IndexedWire

open AxiomADResearch.V3IndexedWire in
#eval show IO Unit from do
  unless (read [3] [["gather","0","1","1","2"],["scatter","0","2","0","0","1"],["output","0"]]).isSome &&
      (read [3] [["gather","0","3"],["output","0"]]).isNone &&
      (read [3] [["broadcast","0","4"],["output","0"]]).isNone &&
      (read [3] [["output","0"],["output","0"]]).isNone &&
      (read [3] [["scatter","0","2","0","1"],["output","0"]]).isNone do
    throw (IO.userError "indexed wire fixture")
  IO.println "PASS indexed wire repeated indices and invalid address/shape/output fixtures"
