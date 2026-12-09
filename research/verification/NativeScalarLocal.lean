import NativeCertifiedWord

namespace AxiomADResearch.NativeScalarLocal
open Aeneas Aeneas.Std Result native_guards NativeV4ScalarFormula NativeCertifiedWord
universe u
variable {T P : Type u}

def localSpec (ops : Operations T) (root : T → T) (fused : T → T → T → T)
    (op : Nat) (a b c z o t : T) : Option (ScalarLocal T) :=
  if op = 0 then some ⟨ops.neg a,(ops.neg o,z,z),(z,z,z,z,z,z)⟩
  else if op = 1 then some ⟨ops.mul a a,(ops.mul t a,z,z),(t,z,z,z,z,z)⟩
  else if op = 2 then
    let y := ops.div o a
    some ⟨y,(ops.mul (ops.neg y) y,z,z),(ops.mul (ops.mul (ops.mul t y) y) y,z,z,z,z,z)⟩
  else if op = 3 then some ⟨ops.add a b,(o,o,z),(z,z,z,z,z,z)⟩
  else if op = 4 then some ⟨ops.sub a b,(o,ops.neg o,z),(z,z,z,z,z,z)⟩
  else if op = 5 then some ⟨ops.mul a b,(b,a,z),(z,o,z,z,z,z)⟩
  else if op = 6 then
    let y := ops.div a b; let inv := ops.div o b
    some ⟨y,(inv,ops.div (ops.neg y) b,z),(z,ops.mul (ops.neg inv) inv,z,ops.mul (ops.mul (ops.mul t y) inv) inv,z,z)⟩
  else if op = 7 then
    let y := root a; let g := ops.div o (ops.mul t y)
    some ⟨y,(g,z,z),(ops.div (ops.neg (ops.div g a)) t,z,z,z,z,z)⟩
  else if op = 8 then some ⟨fused a b c,(b,a,o),(z,o,z,z,z,z)⟩
  else none

theorem scalar_local_parts_spec (inst : RootFma T) (ops : Operations T) (root : T → T)
    (fused : T → T → T → T) (h : ArithmeticRefines inst.ScalarArithmeticInst ops)
    (hr : ∀ a, inst.root a = ok (root a)) (hf : ∀ a b c, inst.fused a b c = ok (fused a b c))
    (op : U8) (a b c z o t : T) :
    scalar_local_parts inst op a b c z o t = ok (localSpec ops root fused op.val a b c z o t) := by
  unfold scalar_local_parts
  have h0 : (0#8#uscalar : U8).val = 0 := by decide
  have h1 : (1#8#uscalar : U8).val = 1 := by decide
  have h2 : (2#8#uscalar : U8).val = 2 := by decide
  have h3 : (3#8#uscalar : U8).val = 3 := by decide
  have h4 : (4#8#uscalar : U8).val = 4 := by decide
  have h5 : (5#8#uscalar : U8).val = 5 := by decide
  have h6 : (6#8#uscalar : U8).val = 6 := by decide
  have h7 : (7#8#uscalar : U8).val = 7 := by decide
  have h8 : (8#8#uscalar : U8).val = 8 := by decide
  split <;> simp_all [localSpec,h.plus,h.minus,h.times,h.opposite,square_parts_spec _ _ h,reciprocal_parts_spec _ _ h,div_parts_spec _ _ h,sqrt_parts_spec _ _ _ h hr,fma_value_spec _ _ hf]

def dot2 (ops : Operations T) (z a b d0 d1 : T) := ops.add (ops.add z (ops.mul a d0)) (ops.mul b d1)
def dot3 (ops : Operations T) (z a b c d0 d1 d2 : T) := ops.add (dot2 ops z a b d0 d1) (ops.mul c d2)

theorem scalar_dot2_spec (inst : ScalarArithmetic T) (ops : Operations T) (h : ArithmeticRefines inst ops) (z a b d0 d1 : T) :
    scalar_dot2 inst z a b d0 d1 = ok (dot2 ops z a b d0 d1) := by
  simp [scalar_dot2,dot2,h.plus,h.times]

theorem scalar_dot3_spec (inst : ScalarArithmetic T) (ops : Operations T) (h : ArithmeticRefines inst ops) (z a b c d0 d1 d2 : T) :
    scalar_dot3 inst z a b c d0 d1 d2 = ok (dot3 ops z a b c d0 d1 d2) := by
  simp [scalar_dot3,dot3,scalar_dot2_spec _ _ h,h.plus,h.times]

def directionSpec (ops : Operations T) (l : ScalarLocal T) (d : T × T × T) (z : T) (w : Nat) : Option (T × (T × T × T)) :=
  let (a,b,c) := l.gradient; let (haa,hab,hac,hbb,hbc,hcc) := l.hessian; let (d0,d1,d2) := d
  if w = 1 then some (ops.mul a d0,(ops.mul haa d0,z,z))
  else if w = 2 then some (dot2 ops z a b d0 d1,(dot2 ops z haa hab d0 d1,dot2 ops z hab hbb d0 d1,z))
  else if w = 3 then some (dot3 ops z a b c d0 d1 d2,(dot3 ops z haa hab hac d0 d1 d2,dot3 ops z hab hbb hbc d0 d1 d2,dot3 ops z hac hbc hcc d0 d1 d2))
  else none

theorem scalar_local_direction_spec (inst : ScalarArithmetic T) (ops : Operations T) (h : ArithmeticRefines inst ops)
    (l : ScalarLocal T) (d : T × T × T) (z : T) (w : U8) :
    scalar_local_direction inst l d z w = ok (directionSpec ops l d z w.val) := by
  rcases l with ⟨v,⟨a,b,c⟩,⟨haa,hab,hac,hbb,hbc,hcc⟩⟩
  rcases d with ⟨d0,d1,d2⟩
  unfold scalar_local_direction
  have h1 : (1#8#uscalar : U8).val = 1 := by decide
  have h2 : (2#8#uscalar : U8).val = 2 := by decide
  have h3 : (3#8#uscalar : U8).val = 3 := by decide
  split <;> simp_all [directionSpec,h.times,scalar_dot2_spec _ _ h,scalar_dot3_spec _ _ h]

theorem certified_local_parts (inst : WordCandidate P) (emit : P → U8 → U64 → U64 → U64 → U64)
    (h : ProviderTotal inst emit) (op : U8) (a b c z o t : CertifiedWord P) :
    scalar_local_parts (CertifiedWord.Insts.Native_guardsRootFma inst) op a b c z o t =
      ok (localSpec (checkedOperations emit) (checkedRoot emit) (checkedFused emit) op.val a b c z o t) := by
  exact scalar_local_parts_spec _ _ _ _ (checked_arithmetic_refines inst emit h) (checked_root_refines inst emit h) (checked_fused_refines inst emit h) _ _ _ _ _ _ _

theorem certified_local_direction (inst : WordCandidate P) (emit : P → U8 → U64 → U64 → U64 → U64)
    (h : ProviderTotal inst emit) (l : ScalarLocal (CertifiedWord P)) (d : CertifiedWord P × CertifiedWord P × CertifiedWord P) (z : CertifiedWord P) (w : U8) :
    scalar_local_direction (CertifiedWord.Insts.Native_guardsScalarArithmetic inst) l d z w =
      ok (directionSpec (checkedOperations emit) l d z w.val) := by
  exact scalar_local_direction_spec _ _ (checked_arithmetic_refines inst emit h) _ _ _ _
end AxiomADResearch.NativeScalarLocal
