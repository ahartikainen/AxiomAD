import NativeBinary64Cells

/-! 151-native-admission: The independently specified binary64 decoder admits one exact parts record.. Exploratory statement; not a native L4 certificate. -/
namespace AxiomADBatch.L4Wave1
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
open AxiomADResearch Aeneas Aeneas.Std Result native_guards NativeBinary64Cells

theorem parts_unique (w : Nat) (a b : Option BinaryParts)
    (ha : partsPost w a) (hb : partsPost w b) : a = b := by
  cases a with
  | none => cases b <;> simp_all [partsPost]
  | some a =>
    cases b with
    | none => simp_all [partsPost]
    | some b =>
      simp only [partsPost] at ha hb
      have hn : a.negative = b.negative := ha.2.1.trans hb.2.1.symm
      have hc : a.coefficient = b.coefficient := UScalar.eq_of_val_eq (ha.2.2.1.trans hb.2.2.1.symm)
      have hp : a.power = b.power := UScalar.eq_of_val_eq (ha.2.2.2.trans hb.2.2.2.symm)
      cases a; cases b; simp_all

end AxiomADBatch.L4Wave1
