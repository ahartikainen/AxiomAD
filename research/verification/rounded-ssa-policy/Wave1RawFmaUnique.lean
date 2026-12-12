import NativeRoundedReverse
import Wave1PartsUnique
import Wave1NearestPostUnique

/-! 151-native-admission: Deterministic exact fused target; product and addend decompositions cannot vary.. Exploratory statement; not a native L4 certificate. -/
namespace AxiomADBatch.L4Wave1
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
open AxiomADResearch
open Aeneas Aeneas.Std Result native_guards
open NativeBinary64Cells NativeBinary64Rounding NativeRoundedArithmeticProof NativeWideRoundedProof
open NativeRoundedEndpointProof NativeRoundedAddSub NativeRoundedMul NativeRoundedDiv NativeRoundedFmaSqrt
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse

theorem raw_fma_unique (u v w : Nat) (a b : Option U64)
    (ha : wideFmaPost u v w a) (hb : wideFmaPost u v w b) : a = b := by
  obtain ⟨x,hx,ha⟩ := ha
  obtain ⟨x',hx',hb⟩ := hb
  have ex := parts_unique u x x' hx hx'
  subst x'
  cases x with
  | none => exact ha.trans hb.symm
  | some x =>
    obtain ⟨y,hy,ha⟩ := ha
    obtain ⟨y',hy',hb⟩ := hb
    have ey := parts_unique v y y' hy hy'
    subst y'
    cases y with
    | none => exact ha.trans hb.symm
    | some y =>
      obtain ⟨z,hz,ha⟩ := ha
      obtain ⟨z',hz',hb⟩ := hb
      have ez := parts_unique w z z' hz hz'
      subst z'
      cases z with
      | none => exact ha.trans hb.symm
      | some z =>
        obtain ⟨p,q,hpn,hpc,hpp,hqn,hqc,hqp,hra⟩ := ha
        obtain ⟨p',q',hpn',hpc',hpp',hqn',hqc',hqp',hrb⟩ := hb
        have ep : p = p' := by
          have hn := hpn.trans hpn'.symm
          have hc : p.coefficient = p'.coefficient := UScalar.eq_of_val_eq (hpc.trans hpc'.symm)
          have hp : p.power = p'.power := UScalar.eq_of_val_eq (hpp.trans hpp'.symm)
          cases p; cases p'; simp_all
        have eq : q = q' := by
          have hn := hqn.trans hqn'.symm
          have hc := hqc.trans hqc'.symm
          have hp : q.power = q'.power := UScalar.eq_of_val_eq (hqp.trans hqp'.symm)
          cases q; cases q'; simp_all
        subst p'; subst q'
        exact nearest_post_unique _ _ a b hra hrb

end AxiomADBatch.L4Wave1
