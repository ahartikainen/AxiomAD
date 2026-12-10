import NativeExactSsaExtendedLocal
import NativeExactSsaExtendedCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace AxiomADResearch.NativeExactSsaExtendedCurves
open Aeneas Aeneas.Std Result native_guards exact_arithmetic
open NativeExactArithmeticProof NativeExactArithmeticCalculus NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactExtendedProof NativeExactExtendedPolicy NativeExactSsaExtendedLocal
open NativeExactSsaExtendedCalculus
open NativeExactDotProof (Pair)
open NativeExactSsaForwardProof (CurveMatches)
open NativeExactSsaSeedProof (ListMatches zero_curve one_curve)
open NativeBinary64Refinement NativeBinary64Negation
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

/-- Transfer a certified affine-line jet to any differentiable curve having
    the same initial point and direction. The outer map is independent of
    the native arithmetic. -/
theorem transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (f g : ℝ → E) (d : E) (p : Pair)
    (hf : HasDerivAt f d 0) (hg : HasDerivAt g d 0) (he : f 0=g 0)
    (hF : DifferentiableAt ℝ F (f 0)) (hm : CurveMatches p (fun s => F (g s))) :
    CurveMatches p (fun s => F (f s)) := by
  obtain ⟨u,du,hu,hdu,hv,hd⟩ := hm
  have h1 := hF.hasFDerivAt.comp_hasDerivAt 0 hf
  have hF' : HasFDerivAt F (fderiv ℝ F (f 0)) (g 0) := by rw [←he]; exact hF.hasFDerivAt
  have h2 := hF'.comp_hasDerivAt 0 hg
  -- Both paths have the same derivative by the Fréchet chain rule.
  have he' : (fderiv ℝ F (f 0)) d=(du:ℝ) := h2.unique hd
  refine ⟨u,du,hu,hdu,?_,?_⟩
  · change F (f 0)=(u:ℝ); rw [he]; exact hv
  · rw [←he']; exact h1

/-- Decoded values and directions are unique. -/
theorem matches_at (p : Pair) (f : Curve) (x dx : ℚ)
    (hm : CurveMatches p f) (hx : wordDecode p.1=some x) (hdx : wordDecode p.2=some dx) :
    f 0=(x:ℝ) ∧ HasDerivAt f (dx:ℝ) 0 := by
  obtain ⟨u,du,hu,hdu,hv,hd⟩ := hm
  have h : u=x := Option.some.inj (hu.symm.trans hx)
  have h' : du=dx := Option.some.inj (hdu.symm.trans hdx)
  exact ⟨h ▸ hv,h' ▸ hd⟩

theorem unary_curve (p : Pair) (f : Curve) (x dx : ℚ) (F : ℝ→ℝ)
    (hf : f 0=(x:ℝ) ∧ HasDerivAt f (dx:ℝ) 0)
    (hF : DifferentiableAt ℝ F (x:ℝ))
    (hm : CurveMatches p (fun s => F (line x dx s))) : CurveMatches p (fun s => F (f s)) := by
  apply transfer F f (line x dx) (dx:ℝ) p hf.2 (line_derivative _ _ _)
  · simp [line,hf.1]
  · rw [hf.1]; exact hF
  · exact hm

theorem binary_curve (p : Pair) (f g : Curve) (x y dx dy : ℚ) (F : ℝ→ℝ→ℝ)
    (hf : f 0=(x:ℝ) ∧ HasDerivAt f (dx:ℝ) 0)
    (hg : g 0=(y:ℝ) ∧ HasDerivAt g (dy:ℝ) 0)
    (hF : DifferentiableAt ℝ (fun z : ℝ×ℝ => F z.1 z.2) ((x:ℝ),(y:ℝ)))
    (hm : CurveMatches p (fun s => F (line x dx s) (line y dy s))) :
    CurveMatches p (fun s => F (f s) (g s)) := by
  apply transfer (fun z : ℝ×ℝ => F z.1 z.2) (fun s => (f s,g s))
    (fun s => (line x dx s,line y dy s)) ((dx:ℝ),(dy:ℝ)) p
    (hf.2.prodMk hg.2) ((line_derivative _ _ _).prodMk (line_derivative _ _ _))
  · simp [line,hf.1,hg.1]
  · simpa only [hf.1,hg.1] using hF
  · exact hm

/-- Lift the exact unary arithmetic postcondition to an arbitrary curve. -/
theorem unary_jet_curve (a : Pair) (f : Curve) (j : UnaryJet)
    (x dx : ℚ) (m : UnaryModel) (F G : ℝ→ℝ)
    (ha : CurveMatches a f) (hx : wordDecode a.1=some x) (hdx : wordDecode a.2=some dx)
    (hr : UnaryResult j m) (hc : UnaryMeaning F G x dx m)
    (hF : DifferentiableAt ℝ F (x:ℝ)) (hG : DifferentiableAt ℝ G (x:ℝ)) :
    CurveMatches (j.value,j.tangent) (fun s => F (f s)) ∧
    CurveMatches (j.gradient,j.hvp) (fun s => G (f s)) := by
  have h := matches_at a f x dx ha hx hdx
  obtain ⟨hv,hg,_,ht,hh⟩ := hc
  exact ⟨unary_curve _ f x dx F h hF ⟨m.value,m.tangent,hr.1,hr.2.1,by simpa [line] using hv.symm,ht⟩,
    unary_curve _ f x dx G h hG ⟨m.gradient,m.hvp,hr.2.2.1,hr.2.2.2,by simpa [line] using hg.symm,hh⟩⟩

/-- Lift value, tangent and both local derivative coefficient jets. -/
theorem binary_jet_curve (a b : Pair) (f g : Curve) (j : BinaryJet)
    (x y dx dy : ℚ) (m : BinaryModel) (F G H : ℝ→ℝ→ℝ)
    (ha : CurveMatches a f) (hb : CurveMatches b g)
    (hx : wordDecode a.1=some x) (hy : wordDecode b.1=some y)
    (hdx : wordDecode a.2=some dx) (hdy : wordDecode b.2=some dy)
    (hr : BinaryResult j m) (hc : BinaryMeaning F G H x y dx dy m)
    (hF : DifferentiableAt ℝ (fun z : ℝ×ℝ => F z.1 z.2) ((x:ℝ),(y:ℝ)))
    (hG : DifferentiableAt ℝ (fun z : ℝ×ℝ => G z.1 z.2) ((x:ℝ),(y:ℝ)))
    (hH : DifferentiableAt ℝ (fun z : ℝ×ℝ => H z.1 z.2) ((x:ℝ),(y:ℝ))) :
    CurveMatches (j.value,j.tangent) (fun s => F (f s) (g s)) ∧
    CurveMatches (j.gradient_a,j.hvp_a) (fun s => G (f s) (g s)) ∧
    CurveMatches (j.gradient_b,j.hvp_b) (fun s => H (f s) (g s)) := by
  have hf := matches_at a f x dx ha hx hdx
  have hg := matches_at b g y dy hb hy hdy
  obtain ⟨hv,hl,hr',_,_,ht,hla,hra⟩ := hc
  exact ⟨binary_curve _ f g x y dx dy F hf hg hF ⟨m.value,m.tangent,hr.1,hr.2.1,by simpa [line] using hv.symm,ht⟩,
    binary_curve _ f g x y dx dy G hf hg hG ⟨m.gradient_a,m.hvp_a,hr.2.2.1,hr.2.2.2.2.1,by simpa [line] using hl.symm,hla⟩,
    binary_curve _ f g x y dx dy H hf hg hH ⟨m.gradient_b,m.hvp_b,hr.2.2.2.1,hr.2.2.2.2.2,by simpa [line] using hr'.symm,hra⟩⟩

open exact_ssa_extended (Instruction Edge Edges NodeJet)

def edgeList (e : Edges) : List Edge := e.first :: e.second.toList ++ e.third.toList

def EdgeMatches (e : Edge) (r : RealEdge) : Prop := e.target.val=r.1 ∧ CurveMatches e.coefficient r.2

def NodeMatches (n : Instruction) (f : List Curve) (z : NodeJet) : Prop :=
  (∀ i ∈ targets n, i<f.length) ∧ domain n (fun i=>f[i]!) 0 ∧
  CurveMatches z.pair (value n (fun i=>f[i]!)) ∧
  List.Forall₂ EdgeMatches (edgeList z.edges) (coefficients n (fun i=>f[i]!))

theorem unary_success {α : Type} (tr : List Pair) (i : Usize)
    (p : U64→U64→Option α→Prop) (pack : Usize→α→NodeJet) (z : NodeJet)
    (h : checkedUnary tr i p pack (some z)) :
    i.val<tr.length ∧ ∃ j, p tr[i.val]!.1 tr[i.val]!.2 (some j) ∧ z=pack i j := by
  unfold checkedUnary at h
  split at h
  next hb =>
    obtain ⟨o,ho,h⟩ := h
    cases o with
    | none => contradiction
    | some j => exact ⟨hb,j,ho,Option.some.inj h⟩
  next => contradiction

theorem binary_success {α : Type} (tr : List Pair) (l r : Usize)
    (p : U64→U64→U64→U64→Option α→Prop) (pack : Usize→Usize→α→NodeJet) (z : NodeJet)
    (h : checkedBinary tr l r p pack (some z)) :
    l.val<tr.length ∧ r.val<tr.length ∧ ∃ j, p tr[l.val]!.1 tr[r.val]!.1 tr[l.val]!.2 tr[r.val]!.2 (some j) ∧ z=pack l r j := by
  unfold checkedBinary at h
  split at h
  next hl =>
    split at h
    next hr =>
      obtain ⟨o,ho,h⟩ := h
      cases o with
      | none => contradiction
      | some j => exact ⟨hl,hr,j,ho,Option.some.inj h⟩
    next => contradiction
  next => contradiction

theorem fma_success (tr : List Pair) (l r t : Usize) (z : NodeJet)
    (h : checkedFma tr l r t (some z)) :
    l.val<tr.length ∧ r.val<tr.length ∧ t.val<tr.length ∧ ∃ j,
      FmaJetPolicy tr[l.val]!.1 tr[r.val]!.1 tr[t.val]!.1 tr[l.val]!.2 tr[r.val]!.2 tr[t.val]!.2 (some j) ∧ z=fmaNode l r t j := by
  unfold checkedFma at h
  split at h
  next hl =>
    split at h
    next hr =>
      split at h
      next ht =>
        obtain ⟨o,ho,h⟩ := h
        cases o with
        | none => contradiction
        | some j => exact ⟨hl,hr,ht,j,ho,Option.some.inj h⟩
      next => contradiction
    next => contradiction
  next => contradiction

/-- The arithmetic policy establishes the real node and each ordered edge
    coefficient, including its directional derivative. -/
theorem local_matches (tr : List Pair) (f : List Curve) (n : Instruction) (z : NodeJet)
    (hm : ListMatches tr f) (hp : localPolicy tr n (some z)) : NodeMatches n f z := by
  cases n with
  | Add l r =>
    obtain ⟨hl,hr,j,hj,rfl⟩ := binary_success tr l r _ _ z hp
    obtain ⟨x,y,dx,dy,hx,hy,hdx,hdy,hdom,hres,hcalc⟩ :=
      (add_complete_refinement _ _ _ _).2.2.2 _ hj j rfl
    have hl' : l.val<f.length := by rw [←hm.1]; exact hl
    have hr' : r.val<f.length := by rw [←hm.1]; exact hr
    have h := binary_jet_curve _ _ _ _ j x y dx dy _ _ _ _ (hm.2 _ hl) (hm.2 _ hr) hx hy hdx hdy hres hcalc (by fun_prop) (by fun_prop) (by fun_prop)
    refine ⟨by simp [targets,hl',hr'],trivial,h.1,?_⟩
    exact .cons ⟨rfl,h.2.1⟩ (.cons ⟨rfl,h.2.2⟩ .nil)
  | Sub l r =>
    obtain ⟨hl,hr,j,hj,rfl⟩ := binary_success tr l r _ _ z hp
    obtain ⟨x,y,dx,dy,hx,hy,hdx,hdy,hdom,hres,hcalc⟩ :=
      (sub_complete_refinement _ _ _ _).2.2.2 _ hj j rfl
    have hl' : l.val<f.length := by rw [←hm.1]; exact hl
    have hr' : r.val<f.length := by rw [←hm.1]; exact hr
    have h := binary_jet_curve _ _ _ _ j x y dx dy _ _ _ _ (hm.2 _ hl) (hm.2 _ hr) hx hy hdx hdy hres hcalc (by fun_prop) (by fun_prop) (by fun_prop)
    refine ⟨by simp [targets,hl',hr'],trivial,h.1,?_⟩
    exact .cons ⟨rfl,h.2.1⟩ (.cons ⟨rfl,h.2.2⟩ .nil)
  | Mul l r =>
    obtain ⟨hl,hr,j,hj,rfl⟩ := binary_success tr l r _ _ z hp
    obtain ⟨x,y,dx,dy,hx,hy,hdx,hdy,hdom,hres,hcalc⟩ :=
      (mul_complete_refinement _ _ _ _).2.2.2 _ hj j rfl
    have hl' : l.val<f.length := by rw [←hm.1]; exact hl
    have hr' : r.val<f.length := by rw [←hm.1]; exact hr
    have h := binary_jet_curve _ _ _ _ j x y dx dy _ _ _ _ (hm.2 _ hl) (hm.2 _ hr) hx hy hdx hdy hres hcalc (by fun_prop) (by fun_prop) (by fun_prop)
    refine ⟨by simp [targets,hl',hr'],trivial,h.1,?_⟩
    exact .cons ⟨rfl,h.2.1⟩ (.cons ⟨rfl,h.2.2⟩ .nil)
  | Div l r =>
    obtain ⟨hl,hr,j,hj,rfl⟩ := binary_success tr l r _ _ z hp
    obtain ⟨x,y,dx,dy,hx,hy,hdx,hdy,hdom,hres,hcalc⟩ :=
      (div_complete_refinement _ _ _ _).2.2.2 _ hj j rfl
    have hl' : l.val<f.length := by rw [←hm.1]; exact hl
    have hr' : r.val<f.length := by rw [←hm.1]; exact hr
    have hy' : (y:ℝ)≠0 := by exact_mod_cast hdom
    have hd := (matches_at tr[r.val]! f[r.val]! y dy (hm.2 _ hr) hy hdy).1
    have hn : (fun z : ℝ×ℝ => z.2) ((x:ℝ),(y:ℝ)) ≠ 0 := hy'
    have hf : DifferentiableAt ℝ (fun z : ℝ×ℝ => z.1) ((x:ℝ),(y:ℝ)) := differentiableAt_fst
    have hg : DifferentiableAt ℝ (fun z : ℝ×ℝ => z.2) ((x:ℝ),(y:ℝ)) := differentiableAt_snd
    have hF : DifferentiableAt ℝ (fun z : ℝ×ℝ => z.1/z.2) ((x:ℝ),(y:ℝ)) := by
      rw [show (fun z : ℝ×ℝ => z.1/z.2) = (fun z : ℝ×ℝ => z.1) * (fun z : ℝ×ℝ => z.2)⁻¹ from by funext z; simp [div_eq_mul_inv]]
      exact hf.mul (hg.inv hn)
    have hG : DifferentiableAt ℝ (fun z : ℝ×ℝ => 1/z.2) ((x:ℝ),(y:ℝ)) := by
      rw [show (fun z : ℝ×ℝ => 1/z.2) = (fun z : ℝ×ℝ => z.2)⁻¹ from by funext z; simp [one_div]]
      exact hg.inv hn
    have hH : DifferentiableAt ℝ (fun z : ℝ×ℝ => -z.1/z.2^2) ((x:ℝ),(y:ℝ)) := by
      rw [show (fun z : ℝ×ℝ => -z.1/z.2^2) = (-(fun z : ℝ×ℝ => z.1)) * ((fun z : ℝ×ℝ => z.2)^2)⁻¹ from by funext z; simp [div_eq_mul_inv]]
      exact hf.neg.mul ((hg.pow 2).inv (pow_ne_zero _ hn))
    have h := binary_jet_curve _ _ _ _ j x y dx dy _ _ _ _ (hm.2 _ hl) (hm.2 _ hr) hx hy hdx hdy hres hcalc hF hG hH
    refine ⟨by simp [targets,hl',hr'],by simpa [domain,hd] using hy',h.1,?_⟩
    exact .cons ⟨rfl,h.2.1⟩ (.cons ⟨rfl,h.2.2⟩ .nil)
  | Square i =>
    obtain ⟨hi,j,hj,rfl⟩ := unary_success tr i _ _ z hp
    obtain ⟨x,dx,hx,hdx,hdom,hres,hcalc⟩ := (square_complete_refinement _ _).2.2.2 _ hj j rfl
    have h := unary_jet_curve _ _ j x dx _ _ _ (hm.2 _ hi) hx hdx hres hcalc (by fun_prop) (by fun_prop)
    refine ⟨by simp [targets,←hm.1,hi],trivial,h.1,?_⟩
    exact .cons ⟨rfl,h.2⟩ .nil
  | Reciprocal i =>
    obtain ⟨hi,j,hj,rfl⟩ := unary_success tr i _ _ z hp
    obtain ⟨x,dx,hx,hdx,hdom,hres,hcalc⟩ := (reciprocal_complete_refinement _ _).2.2.2 _ hj j rfl
    have hx' : (x:ℝ)≠0 := by exact_mod_cast hdom
    have hd := (matches_at tr[i.val]! f[i.val]! x dx (hm.2 _ hi) hx hdx).1
    have hF : DifferentiableAt ℝ (fun a : ℝ => 1/a) (x:ℝ) := (differentiableAt_const (1:ℝ)).div differentiableAt_id hx'
    have hG : DifferentiableAt ℝ (fun a : ℝ => -1/a^2) (x:ℝ) := (differentiableAt_const (-1:ℝ)).div (differentiableAt_id.pow 2) (pow_ne_zero _ hx')
    have h := unary_jet_curve _ _ j x dx _ _ _ (hm.2 _ hi) hx hdx hres hcalc hF hG
    refine ⟨by simp [targets,←hm.1,hi],by simpa [domain,hd] using hx',h.1,?_⟩
    exact .cons ⟨rfl,h.2⟩ .nil
  | Sqrt i =>
    obtain ⟨hi,j,hj,rfl⟩ := unary_success tr i _ _ z hp
    obtain ⟨x,dx,v,hx,hdx,hpos,hxv,hres,hcalc⟩ := (sqrt_complete_refinement _ _).2.2.2 _ hj j rfl
    have hp : (0:ℚ)<x := by rw [hxv]; positivity
    have hx' : (0:ℝ)<(x:ℝ) := by exact_mod_cast hp
    have hd := (matches_at tr[i.val]! f[i.val]! x dx (hm.2 _ hi) hx hdx).1
    have hF : DifferentiableAt ℝ Real.sqrt (x:ℝ) := differentiableAt_id.sqrt hx'.ne'
    have hG : DifferentiableAt ℝ (fun a : ℝ => 1/(2*Real.sqrt a)) (x:ℝ) := (differentiableAt_const (1:ℝ)).div (hF.const_mul 2) (by positivity)
    have hc : UnaryMeaning Real.sqrt (fun a => 1/(2*Real.sqrt a)) x dx ⟨v,dx/(2*v),1/(2*v),-dx/(4*v^3)⟩ := by simpa [UnaryMeaning, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg] using hcalc
    have h := unary_jet_curve _ _ j x dx _ _ _ (hm.2 _ hi) hx hdx hres hc hF hG
    refine ⟨by simp [targets,←hm.1,hi],by simpa [domain,hd] using hx',h.1,?_⟩
    exact .cons ⟨rfl,h.2⟩ .nil
  | Neg i =>
    obtain ⟨hi,j,hj,rfl⟩ := unary_success tr i _ _ z hp
    obtain ⟨x,dx,hx,hdx,hv,hder⟩ := hm.2 _ hi
    unfold NegPolicy at hj
    simp only [hx,hdx,Option.isSome_some,Bool.coe_true,and_self,ite_true] at hj
    have he : j=negJet tr[i.val]!.1 tr[i.val]!.2 := Option.some.inj hj
    subst j
    have hv' : wordDecode (negWord tr[i.val]!.1)=some (-x) := by rw [show wordDecode (negWord tr[i.val]!.1) = (wordDecode tr[i.val]!.1).map Neg.neg from flipped_decode _ ,hx]; rfl
    have hd' : wordDecode (negWord tr[i.val]!.2)=some (-dx) := by rw [show wordDecode (negWord tr[i.val]!.2) = (wordDecode tr[i.val]!.2).map Neg.neg from flipped_decode _ ,hdx]; rfl
    refine ⟨by simp [targets,←hm.1,hi],trivial,?_,?_⟩
    · exact ⟨-x,-dx,hv',hd',by simp [value,hv],by rw [Rat.cast_neg]; change HasDerivAt (-f[i.val]!) (- (dx:ℝ)) 0; exact hder.neg⟩
    · exact .cons ⟨rfl,⟨-1,0,by change wordDecode (13830554455654793216#u64)=some (-1); simpa [MINUS_ONE] using decode_minus_one,by change wordDecode (0#u64)=some 0; exact decode_zero,by norm_num [coefficients],by simpa [coefficients] using hasDerivAt_const (0:ℝ) (-1:ℝ)⟩⟩ .nil
  | Fma l r t =>
    obtain ⟨hl,hr,ht,j,hj,rfl⟩ := fma_success tr l r t z hp
    obtain ⟨x,y,w,dx,dy,dw,hx,hy,hw,hdx,hdy,hdw,hres,hcalc⟩ := (fma_complete_refinement _ _ _ _ _ _).2.2.2 _ hj j rfl
    have h1 := matches_at tr[l.val]! f[l.val]! x dx (hm.2 _ hl) hx hdx
    have h2 := matches_at tr[r.val]! f[r.val]! y dy (hm.2 _ hr) hy hdy
    have h3 := matches_at tr[t.val]! f[t.val]! w dw (hm.2 _ ht) hw hdw
    obtain ⟨hval,hdot,hga,hgb,hgc,hha,hhb,hhc⟩ := hres
    refine ⟨by simp [targets,←hm.1,hl,hr,ht],trivial,?_,?_⟩
    · refine ⟨x*y+w,dx*y+x*dy+dw,hval,hdot,?_,?_⟩
      · simp [value,h1.1,h2.1,h3.1]
      · convert (h1.2.mul h2.2).add h3.2 using 1
        all_goals first | rfl | simp [h1.1,h2.1]
    · exact .cons ⟨rfl,⟨y,dy,hga,hha,h2.1,h2.2⟩⟩ (.cons ⟨rfl,⟨x,dx,hgb,hhb,h1.1,h1.2⟩⟩ (.cons ⟨rfl,⟨1,0,hgc,hhc,by norm_num,by simpa using hasDerivAt_const (0:ℝ) (1:ℝ)⟩⟩ .nil))

end AxiomADResearch.NativeExactSsaExtendedCurves
