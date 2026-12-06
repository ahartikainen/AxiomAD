import AxiomAD

open Lean Elab Command

/-! Audit the imported kernel environment, not source text. Include all
public/private/generated declarations originating in AxiomAD modules. -/
elab "#audit_axiomad" : command => do
  let env ← getEnv
  let allow : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut theoremCount : Nat := 0
  let mut failures : Array (Name × Array Name) := #[]
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx.toNat]!
      if Name.isPrefixOf `AxiomAD modName then
        count := count + 1
        if info.isTheorem then theoremCount := theoremCount + 1
        let axioms ← collectAxioms name
        let bad := axioms.filter (fun ax => !allow.contains ax)
        unless bad.isEmpty do
          failures := failures.push (name,bad)
  if count == 0 || theoremCount == 0 then
    throwError "Axiom audit did not discover library declarations"
  unless failures.isEmpty do
    for (name, axs) in failures do
      logError m!"{name} depends on unexpected axioms: {axs}"
    throwError "Axiom audit failed"
  logInfo m!"PASS: {count} declarations ({theoremCount} theorem declarations); zero unexpected axioms."

#audit_axiomad
