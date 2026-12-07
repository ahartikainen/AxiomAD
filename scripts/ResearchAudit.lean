module
public import Lean

public section

open Lean Elab Command

/-! Check the kernel's local environment rather than parsing theorem source.
The runner inserts this command after the original source. The registered
names must be actual local theorem declarations, and every local constant,
including private helpers and generated declarations, is audited. -/
elab "#auditResearch" "[" ids:ident,* "]" : command => do
  let env := (← getEnv).setExporting false
  let expected := ids.getElems.map (·.getId)
  let allow : List Name := [`propext, `Classical.choice, `Quot.sound]
  let localDecls := env.constants.map₂.toList
  for name in expected do
    match env.constants.map₂.find? name with
    | some info =>
      unless info.isTheorem do
        throwError "Registered declaration {name} is not a theorem"
    | none => throwError "Registered theorem {name} is not local to this module"
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut unsafeCount : Nat := 0
  for (name, info) in localDecls do
    count := count + 1
    if info.isUnsafe then unsafeCount := unsafeCount + 1
    if info.isTheorem then
      thms := thms + 1
      unless expected.contains name do
        logInfo m!"UNREGISTERED THEOREM: {name}"
    let bad := (← collectAxioms name).filter (fun ax => !allow.contains ax)
    unless bad.isEmpty do
      logError m!"{name} depends on unexpected axioms: {bad}"
  if count == 0 then throwError "No local declarations discovered"
  logInfo m!"RESEARCH AUDIT: {count} declarations, {thms} theorems, {unsafeCount} unsafe declarations"
