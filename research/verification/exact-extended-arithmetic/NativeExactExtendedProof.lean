import ExactExtendedArithmetic
import NativeExactArithmeticCalculus
import NativeRoundedArithmeticProof
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace AxiomADResearch.NativeExactExtendedProof
open Aeneas Aeneas.Std Result native_guards exact_arithmetic NativeExactArithmeticProof
open NativeBinary64Refinement NativeExactArithmeticCalculus NativeRoundedArithmeticProof NativeBinary64Rounding NativeBinary64Cells NativeNegateWord
open exact_extended_arithmetic (exact_positive_sqrt_words exact_sqrt_jet TernaryJet exact_fma_jet)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048
set_option linter.unusedSimpArgs false

theorem positive_decode (w : U64) (v : ℚ) (hz : 0 < w.val) (hs : w.val < sign)
    (h : wordDecode w = some v) : 0 < v := by
  have hm : magnitudeIndex w.val = w.val := Nat.mod_eq_of_lt hs
  have hf : magnitudeIndex w.val < infinityIndex := by
    by_contra hn
    have he : w.val / fractionUnit % 2048 = 2047 := by
      unfold infinityIndex fractionUnit sign at *
      omega
    have hnone : wordDecode w = none := by
      simpa [wordDecode, fields, Binary64Certificate.decode, Binary64Certificate.fromBits, fractionUnit, he]
    rw [hnone] at h
    contradiction
  rw [decode_wordValue w hf] at h
  have he : v = wordValue w := (Option.some.inj h).symm
  rw [he,wordValue,hm]
  have hmag : 0 < indexMagnitude w.val := by
    have h := index_strictMono hz
    have hzero : indexMagnitude 0 = 0 := by decide
    omega
  simp only [signedRat,show ¬ sign ≤ w.val by omega,decide_false, Bool.false_eq_true, ite_false]
  exact div_pos (by exact_mod_cast hmag) unit_pos

def PositiveRootPost (a : U64) (r : Option U64) : Prop :=
  ∀ w, r = some w → ∃ x v : ℚ, wordDecode a = some x ∧ wordDecode w = some v ∧ 0 < v ∧ x = v*v

theorem exact_positive_sqrt_spec (a : U64) : exact_positive_sqrt_words a ⦃ r => PositiveRootPost a r ⦄ := by
  unfold exact_positive_sqrt_words
  apply WP.spec_bind (rounded_sqrt_words_spec a)
  intro o _
  cases o with
  | none => simp [PositiveRootPost]
  | some v =>
    dsimp only
    split
    · simp [PositiveRootPost]
    next hn =>
      have hz : 0 < v.val := by
        by_contra h
        apply hn
        apply UScalar.eq_of_val_eq
        simp; omega
      split
      · simp [PositiveRootPost]
      next hs =>
        have hs' : v.val < sign := by
          have hh : ¬ exact_extended_arithmetic.SIGN.val ≤ v.val := hs
          simp [exact_extended_arithmetic.SIGN,sign] at hh ⊢
          exact hh
        apply WP.spec_bind (exact_mul_spec v v)
        intro o ho
        cases o with
        | none => simp [PositiveRootPost]
        | some s =>
          dsimp only
          obtain ⟨x,y,hx,hy,_,hxy⟩ := ho s rfl
          rw [hx] at hy
          cases Option.some.inj hy
          split
          · simp [PositiveRootPost]
          next h =>
            have he : s = a := UScalar.eq_of_val_eq (by simpa using h)
            subst s
            simp only [WP.spec_ok,PositiveRootPost,Option.some.injEq,forall_eq']
            exact ⟨x*x,x,hxy,hx,positive_decode v x hz hs' hx,rfl⟩

/-- The rational root is an explicit witness; no rational square-root operator
    is assumed. The local Hessian-vector coordinate is -d/(4*v^3). -/
def SqrtPost (a da : U64) (r : Option UnaryJet) : Prop :=
  ∀ j, r = some j → ∃ x dx v : ℚ,
    wordDecode a = some x ∧ wordDecode da = some dx ∧ 0 < v ∧ x = v*v ∧
    UnaryResult j ⟨v,dx/(2*v),1/(2*v),-dx/(4*v^3)⟩

theorem exact_sqrt_jet_spec (a da : U64) : exact_sqrt_jet a da ⦃ r => SqrtPost a da r ⦄ := by
  unfold exact_sqrt_jet
  apply WP.spec_bind (exact_positive_sqrt_spec a)
  intro o ho
  cases o with
  | none => simp [SqrtPost]
  | some v =>
    obtain ⟨x,y,hx,hy,hpos,hxy⟩ := ho v rfl
    dsimp only
    have htwo : wordDecode exact_extended_arithmetic.TWO = some 2 := by rw [show exact_extended_arithmetic.TWO = TWO by rw [exact_extended_arithmetic.TWO,TWO]]; exact decode_two
    have hone : wordDecode exact_extended_arithmetic.ONE = some 1 := by rw [show exact_extended_arithmetic.ONE = ONE by rw [exact_extended_arithmetic.ONE,ONE]]; exact decode_one
    apply WP.spec_bind (known_primitive (exact_mul_spec exact_extended_arithmetic.TWO v) htwo hy)
    intro o ho
    cases o with
    | none => simp [SqrtPost]
    | some den =>
      obtain ⟨_,hden⟩ := ho den rfl
      dsimp only
      apply WP.spec_bind (known_primitive (exact_div_spec exact_extended_arithmetic.ONE den) hone hden)
      intro o ho
      cases o with
      | none => simp [SqrtPost]
      | some g =>
        obtain ⟨_,hg⟩ := ho g rfl
        dsimp only
        apply WP.spec_bind (exact_mul_spec g da)
        intro o ho
        cases o with
        | none => simp [SqrtPost]
        | some t =>
          obtain ⟨q,dx,hq,hdx,_,ht⟩ := ho t rfl
          rw [hg] at hq
          cases Option.some.inj hq
          dsimp only
          apply WP.spec_bind (known_primitive (exact_mul_spec exact_extended_arithmetic.TWO a) htwo hx)
          intro o ho
          cases o with
          | none => simp [SqrtPost]
          | some twice =>
            obtain ⟨_,htwice⟩ := ho twice rfl
            dsimp only
            apply WP.spec_bind (known_primitive (exact_div_spec t twice) ht htwice)
            intro o ho
            cases o with
            | none => simp [SqrtPost]
            | some h =>
              obtain ⟨_,hh⟩ := ho h rfl
              dsimp only
              apply WP.spec_bind (negate_decode h)
              intro nh hnh
              rw [hh] at hnh
              simp only [Option.map_some] at hnh
              simp only [WP.spec_ok,SqrtPost,Option.some.injEq,forall_eq']
              refine ⟨x,dx,y,hx,hdx,hpos,hxy,?_⟩
              simp only [UnaryResult,hy,hg,ht,hnh,Option.some.injEq,true_and]
              constructor
              · ring
              · rw [hxy]
                ring

/-- Classical calculus, including the derivative of the gradient along the
    direction. A strictly positive input is essential for this jet. -/
theorem sqrt_calculus (x dx v : ℝ) (hv : 0 < v) (hx : x = v*v) :
    UnaryCalculus Real.sqrt (fun a => 1/(2*Real.sqrt a))
      x dx v (dx/(2*v)) (1/(2*v)) (-dx/(4*v^3)) := by
  have hroot : Real.sqrt x = v := by rw [hx,←pow_two,Real.sqrt_sq hv.le]
  have hxpos : 0 < x := by rw [hx]; positivity
  have hzero : line x dx 0 = x := by simp [line]
  have hline : line x dx 0 ≠ 0 := by rw [hzero]; exact hxpos.ne'
  have hd := (line_derivative x dx 0).sqrt hline
  rw [hzero,hroot] at hd
  refine ⟨hroot.symm,by simp [hroot],?_,hd,?_⟩
  · simpa only [hroot] using Real.hasDerivAt_sqrt hxpos.ne'
  · have hden : 2*Real.sqrt (line x dx 0) ≠ 0 := by rw [hzero,hroot]; positivity
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).div (hd.const_mul 2) hden using 1
    simp only [hzero,hroot,zero_mul,one_mul,zero_sub]
    field_simp [hv.ne']
    ring

def SqrtRealPost (a da : U64) (r : Option UnaryJet) : Prop :=
  ∀ j, r = some j → ∃ x dx v : ℚ,
    wordDecode a = some x ∧ wordDecode da = some dx ∧ 0 < v ∧ x = v*v ∧
    UnaryResult j ⟨v,dx/(2*v),1/(2*v),-dx/(4*v^3)⟩ ∧
    UnaryCalculus Real.sqrt (fun a => 1/(2*Real.sqrt a))
      x dx v (dx/(2*v)) (1/(2*v)) (-dx/(4*v^3))

theorem exact_sqrt_refinement (a da : U64) : exact_sqrt_jet a da ⦃ r => SqrtRealPost a da r ⦄ := by
  apply WP.spec_mono (exact_sqrt_jet_spec a da)
  intro r hr j hj
  obtain ⟨x,dx,v,hx,hdx,hpos,hxy,hj'⟩ := hr j hj
  refine ⟨x,dx,v,hx,hdx,hpos,hxy,hj',?_⟩
  apply sqrt_calculus
  · exact_mod_cast hpos
  · exact_mod_cast hxy

/-- Eight exact coordinates of the independent ternary function x*y+z. -/
def FmaResult (j : TernaryJet) (x y z dx dy dz : ℚ) : Prop :=
  wordDecode j.value = some (x*y+z) ∧ wordDecode j.tangent = some (dx*y+x*dy+dz) ∧
  wordDecode j.gradient_a = some y ∧ wordDecode j.gradient_b = some x ∧
  wordDecode j.gradient_c = some 1 ∧ wordDecode j.hvp_a = some dy ∧
  wordDecode j.hvp_b = some dx ∧ wordDecode j.hvp_c = some 0

def FmaPost (a b c da db dc : U64) (r : Option TernaryJet) : Prop :=
  ∀ j, r = some j → ∃ x y z dx dy dz : ℚ,
    wordDecode a = some x ∧ wordDecode b = some y ∧ wordDecode c = some z ∧
    wordDecode da = some dx ∧ wordDecode db = some dy ∧ wordDecode dc = some dz ∧
    FmaResult j x y z dx dy dz

theorem exact_fma_jet_spec (a b c da db dc : U64) : exact_fma_jet a b c da db dc ⦃ r => FmaPost a b c da db dc r ⦄ := by
  unfold exact_fma_jet
  apply WP.spec_bind (exact_mul_jet_spec a b da db)
  intro o ho
  cases o with
  | none => simp [FmaPost]
  | some p =>
    obtain ⟨x,y,dx,dy,hx,hy,hdx,hdy,_,hp⟩ := ho p rfl
    rcases hp with ⟨hv,ht,hga,hgb,hha,hhb⟩
    simp only [mulModel] at hv ht hga hgb hha hhb
    dsimp only
    apply WP.spec_bind (exact_add_spec p.value c)
    intro o ho
    cases o with
    | none => simp [FmaPost]
    | some v =>
      obtain ⟨s,z,hs,hz,_,hv'⟩ := ho v rfl
      rw [hv] at hs
      cases Option.some.inj hs
      dsimp only
      apply WP.spec_bind (exact_add_spec p.tangent dc)
      intro o ho
      cases o with
      | none => simp [FmaPost]
      | some t =>
        obtain ⟨u,dz,hu,hdz,_,ht'⟩ := ho t rfl
        rw [ht] at hu
        cases Option.some.inj hu
        dsimp only
        simp only [WP.spec_ok,FmaPost,Option.some.injEq,forall_eq']
        refine ⟨x,y,z,dx,dy,dz,hx,hy,hz,hdx,hdy,hdz,?_⟩
        simp [FmaResult,hv',ht',hga,hgb,hha,hhb,show wordDecode exact_extended_arithmetic.ONE = some 1 by rw [show exact_extended_arithmetic.ONE = ONE by rw [exact_extended_arithmetic.ONE,ONE]]; exact decode_one,decode_zero]

def FmaCalculus (x y z dx dy dz : ℝ) : Prop :=
  HasDerivAt (fun a => a*y+z) y x ∧
  HasDerivAt (fun b => x*b+z) x y ∧
  HasDerivAt (fun c => x*y+c) 1 z ∧
  HasDerivAt (fun s => line x dx s * line y dy s + line z dz s) (dx*y+x*dy+dz) 0 ∧
  HasDerivAt (line y dy) dy 0 ∧ HasDerivAt (line x dx) dx 0 ∧
  HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 0

theorem fma_calculus (x y z dx dy dz : ℝ) : FmaCalculus x y z dx dy dz := by
  refine ⟨?_,?_,?_,?_,line_derivative y dy 0,line_derivative x dx 0,hasDerivAt_const 0 (1:ℝ)⟩
  · convert ((hasDerivAt_id x).mul_const y).add (hasDerivAt_const x z) using 1 <;> first | rfl | simp [id_eq, Pi.add_apply]
  · convert ((hasDerivAt_id y).const_mul x).add (hasDerivAt_const y z) using 1 <;> first | rfl | simp [id_eq, Pi.add_apply]
  · convert (hasDerivAt_const z (x*y)).add (hasDerivAt_id z) using 1 <;> first | rfl | simp [id_eq, Pi.add_apply]
  · convert ((line_derivative x dx 0).mul (line_derivative y dy 0)).add (line_derivative z dz 0) using 1
    simp [line]

def FmaRealPost (a b c da db dc : U64) (r : Option TernaryJet) : Prop :=
  ∀ j, r = some j → ∃ x y z dx dy dz : ℚ,
    wordDecode a = some x ∧ wordDecode b = some y ∧ wordDecode c = some z ∧
    wordDecode da = some dx ∧ wordDecode db = some dy ∧ wordDecode dc = some dz ∧
    FmaResult j x y z dx dy dz ∧ FmaCalculus x y z dx dy dz

theorem exact_fma_refinement (a b c da db dc : U64) : exact_fma_jet a b c da db dc ⦃ r => FmaRealPost a b c da db dc r ⦄ := by
  apply WP.spec_mono (exact_fma_jet_spec a b c da db dc)
  intro r hr j hj
  obtain ⟨x,y,z,dx,dy,dz,hx,hy,hz,hdx,hdy,hdz,hres⟩ := hr j hj
  exact ⟨x,y,z,dx,dy,dz,hx,hy,hz,hdx,hdy,hdz,hres,fma_calculus x y z dx dy dz⟩

end AxiomADResearch.NativeExactExtendedProof
