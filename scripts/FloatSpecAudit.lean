import Lean

open Lean Elab Command

/-! Audit the declarations actually loaded from FloatSpec's freshly built
modules. Imported declarations' transitive axiom dependencies are obtained
from Lean's kernel environment, not by scanning proof text. -/
elab "#auditFloatSpec" : command => do
  let env := (← getEnv).setExporting false
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut total : Nat := 0
  let mut theorems : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if (`FloatSpec).isPrefixOf mod || mod == `FloatSpecRoles then
      let mut count : Nat := 0
      let mut thms : Nat := 0
      let mut unsafeCount : Nat := 0
      let mut unsafeNames : Array String := #[]
      let mut used : Array Name := #[]
      for info in env.header.moduleData[i]!.constants do
        count := count + 1
        if info.isTheorem then thms := thms + 1
        if info.isUnsafe then
          unsafeCount := unsafeCount + 1
          unsafeNames := unsafeNames.push info.name.toString
        let axioms ← collectAxioms info.name
        for ax in axioms do
          unless used.contains ax do used := used.push ax
          unless allowed.contains ax do
            logError m!"{mod}: {info.name} depends on unexpected axiom {ax}"
      modules := modules + 1
      total := total + count
      theorems := theorems + thms
      let row := Json.mkObj [("module", toJson mod.toString),
        ("declarations", toJson count), ("theorems", toJson thms),
        ("unsafe", toJson unsafeCount), ("unsafe_names", toJson unsafeNames), ("axioms", toJson (used.map Name.toString))]
      logInfo m!"FLOATSPEC MODULE: {row.compress}"
  if modules == 0 || total == 0 then throwError "No FloatSpec declarations loaded"
  logInfo m!"FLOATSPEC AUDIT: {modules} modules, {total} declarations, {theorems} theorems"
