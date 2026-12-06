import AxiomAD.Runtime

/-! Data-only, versioned bytecode interchange. Deserialization always validates
register bounds. No native compiler or executable code is loaded. -/
namespace AxiomAD

structure PortableProgram where
  schemaVersion : Nat
  graph : Graph
  deriving Lean.ToJson, Lean.FromJson

def schemaVersion : Nat := 1

def encode (g : Graph) : String :=
  (Lean.toJson ({schemaVersion := schemaVersion, graph := g} : PortableProgram)).compress

def decode (s : String) : Except String PreparedGraph := do
  let j ← Lean.Json.parse s
  let p : PortableProgram ← Lean.fromJson? j
  if p.schemaVersion != schemaVersion then throw "Unsupported AxiomAD schema version"
  prepare p.graph

end AxiomAD
