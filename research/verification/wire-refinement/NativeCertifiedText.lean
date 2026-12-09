import Std

/-! Production text codec for the certified arithmetic adapter. Pure functions
separate canonical decimal/framing semantics from process transport. The
receipt encoder does not perform numerical arithmetic or issue certificates. -/
namespace AxiomADResearch.NativeCertifiedText

set_option autoImplicit false

def encodeLine (xs : List Nat) : String := String.intercalate " " (xs.map toString)

def splitFields (s : String) : List String := (s.split ' ').toList.map String.Slice.copy

def parseLine (line : String) : Option (List Nat) := do
  let fields ← (splitFields line).mapM String.toNat?
  if fields.length > 256 || fields.any (· ≥ 2^64) || encodeLine fields != line then none else some fields

/-- The marker and every field are separated by exactly one ASCII space.
The executable adapter appends the terminal newline when writing stdout. -/
def receiptLine (packet : List Nat) (radii : List (Nat × Nat)) : String :=
  String.intercalate " " (["AXIOMAD-CERT-1"] ++
    ([packet.length] ++ packet ++ [radii.length] ++ radii.flatMap (fun p => [p.1,p.2])).map toString)

/-- Encode only valid nonnegative radii. Arbitrarily large numerator and
    denominator values are retained, never narrowed to machine words. -/
def radiusPairs (rs : List Rat) : List (Nat × Nat) := rs.map fun q => (q.num.toNat,q.den)

def encodeReceipt (packet : List Nat) (rs : List Rat) : Option String :=
  if rs.isEmpty || rs.length > 49 || rs.any (fun q => q.num < 0) then none else
    some (receiptLine packet (radiusPairs rs))

end AxiomADResearch.NativeCertifiedText
