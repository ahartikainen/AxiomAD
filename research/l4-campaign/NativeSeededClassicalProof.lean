import NativeSeededTransport
import SeededCoreComposition

/-! Lift the classical/numerical contract of the dense rounded core across
    the freshly proved native activity wrapper. Inactive coordinates have
    zero exported derivatives; intermediate adjoints retain their core jet. -/
namespace AxiomAD.L4Campaign.NativeSeededClassical
open Aeneas Aeneas.Std Result native_guards
open AxiomADResearch
open NativeRoundedLocal NativeRoundedForward NativeRoundedReverse
open NativeRoundedClassicalLocal NativeRoundedClassicalForward NativeRoundedClassicalReverse
open NativeRoundedClassical
open NativeRoundedNumericalBounds (realValue realAtRank_zero)
open AxiomAD.L4Campaign.NativeSeedPolicy AxiomAD.L4Campaign.NativeWorkspace
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev W := NativeSeededWrapper.Output

-- The returned partial is restricted to the active-coordinate subspace.
-- No differentiability at a rejected point is claimed.
noncomputable def exportedPartial (a : Slice Bool) (x : Inputs) (c : Code) (s : Inputs) (i : Nat) : Curve :=
  if a.val[i]? = some false then fun _ => 0 else SeededCoreComposition.weightedPartial x c s i

noncomputable def exportedReal (a : Slice Bool) (r : RealTrace) (i : Nat) : RealPair :=
  if a.val[i]? = some false then (0,0) else r i

private theorem zero_matches : wordMatches NativeSeededWrapper.zeroWord 0 := by
  have hz : RoundedWordOrder.rank (0#64) = 0 := by decide
  have hreal : realValue (0#64) = 0 := by
    change NativeRoundedNumericalBounds.realAtRank (RoundedWordOrder.rank (0#64)) = 0
    rw [hz, realAtRank_zero]
  constructor
  · change NativeRoundedBoundsProof.valid {estimate := 0#u64, lower := 0#u64, upper := 0#u64}
    unfold NativeRoundedBoundsProof.valid
    decide
  · change realValue (0#64) ≤ 0 ∧ 0 ≤ realValue (0#64)
    simp [hreal]

theorem zero_certified : pairCertified (NativeSeededWrapper.zeroWord, NativeSeededWrapper.zeroWord) (0,0) :=
  pair_error _ _ ⟨zero_matches,zero_matches⟩

-- Both the primal trace and the entire exported adjoint tape are certified;
-- coordinate partials additionally identify the actual classical derivatives
-- on the masked input line. A rejected core is allowed to return none.
noncomputable def wrapperPost (x : Inputs) (a : Slice Bool) (c : Code) (s : Inputs) (out : W) : Prop :=
  tapeAdmitted x.length a.length c.length s.length ∧
  out.1.length = x.length+c.length ∧ out.2.length = x.length+c.length ∧
  ∃ v, NativeSeededWrapper.maskReference x a = some v ∧
    let m := alloc.vec.Vec.deref v
    visited m c c.length ∧
    (∀ (i : Nat) (hi : i < out.1.val.length), DifferentiableAt ℝ (primalCurves m c i) 0 ∧
        pairCertified out.1.val[i] (jet (primalCurves m c i) 0)) ∧
    (∀ (i : Nat) (hi : i < out.2.val.length), pairCertified out.2.val[i]
        (exportedReal a (reversePrefix m.length c.length (forwardRef m c c.length).2 (inputReal s) c.length) i)) ∧
    (∀ (i : Nat) (hi : i < out.2.val.length), a.val[i]? = some false →
        out.2.val[i] = (NativeSeededWrapper.zeroWord,NativeSeededWrapper.zeroWord)) ∧
    (∀ (i : Nat) (hi : i < out.2.val.length), i < x.length →
        DifferentiableAt ℝ (exportedPartial a m c s i) 0 ∧
        pairCertified out.2.val[i] (jet (exportedPartial a m c s i) 0))

/-- The actual extracted staged seeded_ad has the numerical and classical
    postcondition, with no additional propositional premise. -/
theorem seeded_wrapper_classical (x : Inputs) (a : Slice Bool) (c : Code) (s : Inputs) :
    rounded_ssa.seeded.seeded_ad x a c s ⦃ r => success r (wrapperPost x a c s) ⦄ := by
  classical
  let Q : NativeSeededTransport.CorePost := fun m v =>
    SeededCoreComposition.denseMatches m c s v ∧
    (∀ (i : Nat) (hi : i < v.1.val.length), DifferentiableAt ℝ (primalCurves m c i) 0 ∧
      pairCertified v.1.val[i] (jet (primalCurves m c i) 0)) ∧
    (∀ (i : Nat) (hi : i < v.2.val.length), i < m.length →
      DifferentiableAt ℝ (SeededCoreComposition.weightedPartial m c s i) 0 ∧
      pairCertified v.2.val[i] (jet (SeededCoreComposition.weightedPartial m c s i) 0))
  have hc (m : Inputs) : NativeSeededWrapper.denseCore m c s ⦃ r => ∀ o, r = some o →
      Q m o ∧ o.2.length = m.length+c.length ⦄ := by
    change SeededCoreComposition.denseCore m c s ⦃ r => ∀ o, r = some o →
      Q m o ∧ o.2.length = m.length+c.length ⦄
    apply WP.spec_mono (SeededCoreComposition.dense_core_classical m c s)
    intro r hr o ho
    have h := hr o ho
    exact ⟨h,h.1.2.2.2.2.1⟩
  apply WP.spec_mono (NativeSeededTransport.wrapper_transport x a c s Q hc)
  intro r hr out hout
  obtain ⟨ha,v,core,hm,hq,hj,he,hadjOut⟩ := hr out hout
  have hl := NativeSeededWrapper.mask_reference_length x a v hm
  have hmLen : (alloc.vec.Vec.deref v).length = x.length := by simpa [alloc.vec.Vec.deref,Slice.from_val] using hl
  obtain ⟨hcore,htrace,hpartial⟩ := hq
  obtain ⟨_,_,_,ht,_,hvis,_,hadj⟩ := hcore
  let z := (NativeSeededWrapper.zeroWord, NativeSeededWrapper.zeroWord)
  have hlen : (ActivityComposition.project z a.val core.2.val).length = core.2.val.length := ActivityComposition.project_length _ _ _
  have hAdjLen : out.2.val.length = core.2.val.length := by rw [hadjOut]; exact hlen
  unfold wrapperPost
  refine ⟨ha,?_,?_,v,hm,?_⟩
  · rw [he,ht,hmLen]
  · change out.2.val.length = x.length+c.length
    rw [hAdjLen]; exact hj
  · refine ⟨hvis,?_,?_,?_,?_⟩
    · rw [he]; exact htrace
    · intro i hi
      have hi' : i < core.2.val.length := by rwa [hAdjLen] at hi
      have hproj : i < (ActivityComposition.project z a.val core.2.val).length := by rwa [hlen]
      have hp : out.2.val[i] = if a.val[i]? = some false then z else core.2.val[i] := by
        have hg := congrArg (fun ys : List Pair => ys[i]?) hadjOut
        rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hproj] at hg
        exact (Option.some.inj hg).trans (NativeSeededTransport.project_get z a.val core.2.val i hi' hproj)
      rw [hp]
      unfold exportedReal
      by_cases h : a.val[i]? = some false
      · simp only [ite_eq_left h]; exact zero_certified
      · simp only [ite_eq_right h]; exact pair_error _ _ (hadj i hi')
    · intro i hi hf
      have hi' : i < core.2.val.length := by rwa [hAdjLen] at hi
      have hproj : i < (ActivityComposition.project z a.val core.2.val).length := by rwa [hlen]
      have hg := congrArg (fun ys : List Pair => ys[i]?) hadjOut
      rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hproj] at hg
      rw [Option.some.inj hg,NativeSeededTransport.project_get z a.val core.2.val i hi' hproj,ite_eq_left hf]
    · intro i hi hin
      have hi' : i < core.2.val.length := by rwa [hAdjLen] at hi
      have hproj : i < (ActivityComposition.project z a.val core.2.val).length := by rwa [hlen]
      have hg := congrArg (fun ys : List Pair => ys[i]?) hadjOut
      rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hproj] at hg
      rw [Option.some.inj hg,NativeSeededTransport.project_get z a.val core.2.val i hi' hproj]
      unfold exportedPartial
      by_cases h : a.val[i]? = some false
      · simp only [ite_eq_left h]
        refine ⟨differentiableAt_const _,?_⟩
        simpa [jet] using zero_certified
      · simp only [ite_eq_right h]
        exact hpartial i hi' (by rwa [hmLen])

end AxiomAD.L4Campaign.NativeSeededClassical
