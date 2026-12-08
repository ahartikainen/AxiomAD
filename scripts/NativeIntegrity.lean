module
public import Lean

public section

open Lean Elab Command

/-! Serialize kernel expressions, not pretty-printed statements or proof source.
Binder names and source metadata are deliberately ignored. Universe parameter
names and private declaration names are conservative review boundaries. -/
private meta def tagged (tag : String) (xs : Array Json) : Json :=
  .arr (#[toJson tag] ++ xs)

private meta partial def exprJson : Expr → Json
  | .bvar i => tagged "bvar" #[toJson i]
  | .fvar n => tagged "fvar" #[toJson (reprStr n)]
  | .mvar n => tagged "mvar" #[toJson (reprStr n)]
  | .sort u => tagged "sort" #[toJson (reprStr u)]
  | .const n us => tagged "const" #[toJson (reprStr n), toJson (us.map reprStr)]
  | .app f a => tagged "app" #[exprJson f, exprJson a]
  | .lam _ t b bi => tagged "lam" #[toJson (reprStr bi), exprJson t, exprJson b]
  | .forallE _ t b bi => tagged "forall" #[toJson (reprStr bi), exprJson t, exprJson b]
  | .letE _ t v b nd => tagged "let" #[exprJson t, exprJson v, exprJson b, toJson nd]
  | .lit l => tagged "lit" #[toJson (reprStr l)]
  | .mdata _ e => exprJson e
  | .proj n i e => tagged "proj" #[toJson (reprStr n), toJson i, exprJson e]

/-- The type and definitional content of each local declaration. Theorem proof
    bodies are excluded; their kernel types are not. Generated Rust function
    bodies are excluded later by the runner, never by a user-edited theorem. -/
private meta def declJson (info : ConstantInfo) : Json := Id.run do
  let mut refs := info.type.getUsedConstants
  let mut body := Json.null
  let mut kind := "unknown"
  match info with
  | .thmInfo _ => kind := "theorem"
  | .defnInfo v =>
    kind := "definition"
    body := exprJson v.value
    refs := refs ++ v.value.getUsedConstants
  | .opaqueInfo v =>
    kind := "opaque"
    body := exprJson v.value
    refs := refs ++ v.value.getUsedConstants
  | .axiomInfo _ => kind := "axiom"
  | .inductInfo v =>
    kind := "inductive"
    body := toJson (v.all.map toString, v.ctors.map toString, v.numParams, v.numIndices,
      v.numNested, v.isRec, v.isReflexive)
    refs := refs ++ v.all.toArray ++ v.ctors.toArray
  | .ctorInfo v =>
    kind := "constructor"
    body := toJson (v.induct.toString, v.cidx, v.numParams, v.numFields)
    refs := refs.push v.induct
  | .recInfo v =>
    kind := "recursor"
    body := Json.mkObj [("parameters", toJson (v.numParams, v.numIndices, v.numMotives, v.numMinors, v.k)),
      ("rules", toJson (v.rules.map fun r => (r.ctor.toString, r.nfields, exprJson r.rhs)))]
    refs := refs ++ v.all.toArray
    for r in v.rules do
      refs := refs.push r.ctor ++ r.rhs.getUsedConstants
  | .quotInfo _ => kind := "quotient"
  return Json.mkObj [("name", toJson info.name.toString), ("kind", toJson kind),
    ("levels", toJson (info.levelParams.map reprStr)), ("type", exprJson info.type),
    ("body", body), ("unsafe", toJson info.isUnsafe), ("partial", toJson info.isPartial),
    ("references", toJson (refs.map Name.toString)),
    ("type_references", toJson (info.type.getUsedConstants.map Name.toString)),
    ("proof_references", toJson (if info.isTheorem then
      (info.value? (allowOpaque := true)).map (fun v => v.getUsedConstants.map Name.toString) |>.getD #[]
      else #[]))]

elab "#auditNativeContracts" : command => do
  let env := (← getEnv).setExporting false
  for (_, info) in env.constants.map₂.toList do
    logInfo m!"NATIVE DECL: {(declJson info).compress}"
