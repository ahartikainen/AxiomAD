import StructuredWire

namespace AxiomADResearch.StructuredBytecode

open AxiomADResearch.StructuredWire
open scoped BigOperators
variable {K : Type} [Field K] [DecidableEq K]

/-- Dynamic register buffers used after serialization. The checked reader
recovers a typed vector only when the address and width are valid. -/
abbrev Registers (K : Type) := List (List K)
def encodeVector {n : Nat} (x : Fin n → K) : List K := List.ofFn x

def readVector (e : Registers K) (r n : Nat) : Option (Fin n → K) := do
  let v ← e[r]?
  if h : v.length = n then
    some (fun i => v[i.val]'(h ▸ i.isLt))
  else none

omit [DecidableEq K] [Field K] in
theorem read_roundtrip {n : Nat} (e : Registers K) (r : Nat) (x : Fin n → K)
    (h : e[r]? = some (encodeVector x)) : readVector e r n = some x := by
  simp [readVector,h,encodeVector]

omit [DecidableEq K] [Field K] in
theorem read_missing (e : Registers K) (r n : Nat) (h : e[r]? = none) :
    readVector e r n = none := by simp [readVector,h]

omit [DecidableEq K] [Field K] in
theorem read_wrong_width (e : Registers K) (r n : Nat) (v : List K)
    (h : e[r]? = some v) (hn : v.length ≠ n) : readVector e r n = none := by
  simp [readVector,h,hn]

/-- The token-level opcode retains typed payloads. Raw text lexing and the
Rust parser are distinct from this verified checked execution model. The
compiler emits only primitive actions, never a compound plan in one atom. -/
inductive Atom (K : Type) where
  | apply {m n : Nat} (p : Plan K m n) (r : Nat)
  | add (n r s : Nat)

def step (e : Registers K) : Atom K → Option (Registers K)
  | .apply (n := n) p r => do
    let x ← readVector e r n
    pure (encodeVector (run p x) :: e)
  | .add n r s => do
    let x ← readVector e r n
    let y ← readVector e s n
    pure (encodeVector (fun i => x i + y i) :: e)

def execute (code : List (Atom K)) (e : Registers K) : Option (Registers K) :=
  code.foldlM step e

omit [DecidableEq K] in
theorem execute_append (a b : List (Atom K)) (e : Registers K) :
    execute (a++b) e = (execute a e).bind (execute b) := by
  unfold execute
  rw [List.foldlM_append]
  rfl

/-- Flatten exactly the same tree order as StructuredWire.emit, using
relative addresses. For addition, the right plan must reach past all
registers emitted by the left plan. For composition, the latest register
is the output of the inner plan. -/
def lowerCode : {m n : Nat} → Plan K m n → Nat → List (Atom K)
  | _,_,.linear s,r => [.apply (.linear s) r]
  | _,_,.lowrank u v,r => [.apply (.lowrank u v) r]
  | _,_,.kron p,r => [.apply (.kron p) r]
  | m,_,.add a b,r =>
    let l := lowerCode a r
    let q := lowerCode b (r+l.length)
    l ++ q ++ [.add m q.length 0]
  | _,_,.chain a b,r => lowerCode b r ++ lowerCode a 0

private theorem shift_index {α : Type} (a b : List α) (r : Nat) :
    (a++b)[r+a.length]? = b[r]? := by
  rw [List.getElem?_append_right (by omega)]
  congr 1
  omega

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

omit [DecidableEq K] in
/-- Actual flat-code execution produces exactly the typed plan output and
retains all pre-existing registers as a suffix. The prefix length is the
number of emitted instructions, enabling further compositional lowering. -/
theorem lower_exec {m n : Nat} (p : Plan K m n) (r : Nat) (e : Registers K)
    (x : Fin n → K) (hx : e[r]? = some (encodeVector x)) :
    ∃ extra : Registers K, 1+extra.length = (lowerCode p r).length ∧
      execute (lowerCode p r) e = some ((encodeVector (run p x)::extra)++e) := by
  induction p generalizing r e with
  | linear s =>
    refine ⟨[],by simp [lowerCode],?_⟩
    simp [lowerCode,execute,step,read_roundtrip e r x hx]
  | lowrank u v =>
    refine ⟨[],by simp [lowerCode],?_⟩
    simp [lowerCode,execute,step,read_roundtrip e r x hx]
  | kron p =>
    refine ⟨[],by simp [lowerCode],?_⟩
    simp [lowerCode,execute,step,read_roundtrip e r x hx]
  | add a b ha hb =>
    obtain ⟨ea,na,ra⟩ := ha r e x hx
    let va := encodeVector (run a x)
    let e₁ := (va::ea)++e
    have hl : (va::ea).length = (lowerCode a r).length := by
      change ea.length+1 = _
      omega
    have he : e₁[r+(lowerCode a r).length]? = some (encodeVector x) := by
      change ((va::ea)++e)[r+(lowerCode a r).length]? = _
      rw [← hl,shift_index,hx]
    obtain ⟨eb,nb,rb⟩ := hb (r+(lowerCode a r).length) e₁ x he
    let vb := encodeVector (run b x)
    let e₂ := (vb::eb)++e₁
    have hr : e₂[(lowerCode b (r+(lowerCode a r).length)).length]? = some va := by
      have hh : (vb::eb).length = (lowerCode b (r+(lowerCode a r).length)).length := by
        change eb.length+1 = _
        omega
      change ((vb::eb)++e₁)[(lowerCode b (r+(lowerCode a r).length)).length]? = _
      rw [← hh,show (vb::eb).length = 0+(vb::eb).length by omega,shift_index]
      rfl
    have hs : e₂[0]? = some vb := rfl
    have aRead := read_roundtrip e₂ (lowerCode b (r+(lowerCode a r).length)).length (run a x) hr
    have bRead := read_roundtrip e₂ 0 (run b x) hs
    refine ⟨(vb::eb)++(va::ea), ?_, ?_⟩
    · simp only [lowerCode,List.length_append,List.length_cons,List.length_nil]
      omega
    · simp only [lowerCode,execute_append,ra,Option.bind_some]
      change ((execute (lowerCode b (r+(lowerCode a r).length)) e₁).bind _) = _
      rw [rb]
      simp only [Option.bind_some]
      change execute [.add _ _ _] e₂ = _
      simp only [execute,List.foldlM_cons,List.foldlM_nil,step,aRead,bRead,pure]
      simp [run,va,vb,e₂,e₁,get_ofFn',List.append_assoc]
  | chain a b ha hb =>
    obtain ⟨eb,nb,rb⟩ := hb r e x hx
    let vb := encodeVector (run b x)
    let e₁ := (vb::eb)++e
    have he : e₁[0]? = some (encodeVector (run b x)) := rfl
    obtain ⟨ea,na,ra⟩ := ha 0 e₁ (run b x) he
    refine ⟨ea++(vb::eb), ?_, ?_⟩
    · simp only [lowerCode,List.length_append,List.length_cons]
      omega
    · simp only [lowerCode,execute_append,rb,Option.bind_some]
      change execute (lowerCode a 0) e₁ = _
      rw [ra]
      have hv : (Vector.ofFn (run b x)).get = run b x := funext (get_ofFn' _)
      simp [run,vb,e₁,hv,List.append_assoc]

end AxiomADResearch.StructuredBytecode
