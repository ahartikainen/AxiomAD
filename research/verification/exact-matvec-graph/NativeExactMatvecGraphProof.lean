import ExactMatvecGraph
import NativeExactMatvecProof

namespace AxiomADResearch.NativeExactMatvecGraphProof
open Aeneas Aeneas.Std Result native_guards exact_matvec_graph exact_arithmetic exact_matvec
open NativeExactArithmeticProof NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof NativeExactMatvecProof
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

/-- The arithmetic node policy is independent of native dispatch. -/
def nodePolicy (op : U8) (a b : Pair) : Option BinaryJet → Prop :=
  if op.val=0 then AddJetPolicy a.1 b.1 a.2 b.2
  else if op.val=1 then SubJetPolicy a.1 b.1 a.2 b.2
  else MulJetPolicy a.1 b.1 a.2 b.2

def graphPolicy (a x : Words) (rows l r : Usize) (op : U8) : Option Pair → Prop :=
  if op.val≤2 then RBind (rowPolicy a x rows l) (fun u =>
    RBind (rowPolicy a x rows r) (fun v => RBind (nodePolicy op u v) (fun z => Return (z.value,z.tangent))))
  else fun o => o=none

theorem node_functional (op : U8) (a b : Pair) : Functional (nodePolicy op a b) := by
  unfold nodePolicy
  split
  · exact add_jet_functional _ _ _ _
  · split
    · exact sub_jet_functional _ _ _ _
    · exact mul_jet_functional _ _ _ _

theorem graph_functional (a x : Words) (rows l r : Usize) (op : U8) :
    Functional (graphPolicy a x rows l r op) := by
  unfold graphPolicy
  split
  · apply rbind_functional (row_functional a x rows l)
    intro u
    apply rbind_functional (row_functional a x rows r)
    intro v
    apply rbind_functional (node_functional op u v)
    intro z; exact return_functional _
  · intro o p ho hp; exact ho.trans hp.symm

theorem graph_policy (a x : Words) (rows l r : Usize) (op : U8) :
    exact_matvec_binary a x rows l r op ⦃ o => graphPolicy a x rows l r op o ⦄ := by
  unfold exact_matvec_binary
  split
  next h =>
    have hb : ¬op.val≤2 := by scalar_tac
    simp [WP.spec_ok,graphPolicy,hb]
  next h =>
    have hb : op.val≤2 := by scalar_tac
    simp only [graphPolicy,ite_eq_left hb]
    apply WP.spec_bind (row_policy a x rows l)
    intro o ho
    cases o with
    | none => exact (WP.spec_ok _).mpr ⟨none,ho,rfl⟩
    | some u =>
      apply WP.spec_bind (row_policy a x rows r)
      intro o' ho'
      cases o' with
      | none => exact (WP.spec_ok _).mpr ⟨some u,ho,none,ho',rfl⟩
      | some v =>
        have hnode : (if op=0#u8 then exact_add_jet u.1 v.1 u.2 v.2
            else if op=1#u8 then exact_sub_jet u.1 v.1 u.2 v.2
            else exact_mul_jet u.1 v.1 u.2 v.2) ⦃ z => nodePolicy op u v z ⦄ := by
          unfold nodePolicy
          split
          next h =>
            have hz : op.val=0 := by scalar_tac
            simp only [hz,ite_true]
            exact add_policy_spec _ _ _ _
          next h =>
            have hz : op.val≠0 := by scalar_tac
            simp only [hz,ite_false]
            split
            next h =>
              have hz' : op.val=1 := by scalar_tac
              simp only [hz',ite_true]
              exact sub_policy_spec _ _ _ _
            next h =>
              have hz' : op.val≠1 := by scalar_tac
              simp only [hz',ite_false]
              exact mul_policy_spec _ _ _ _
        apply WP.spec_bind hnode
        intro z hz
        cases z with
        | none => exact (WP.spec_ok _).mpr ⟨some u,ho,some v,ho',none,hz,rfl⟩
        | some z => exact (WP.spec_ok _).mpr ⟨some u,ho,some v,ho',some z,hz,rfl⟩

abbrev valueModel (op : Nat) (u v : ℚ) : ℚ := if op=0 then u+v else if op=1 then u-v else u*v
abbrev tangentModel (op : Nat) (u v du dv : ℚ) : ℚ := if op=0 then du+dv else if op=1 then du-dv else du*v+u*dv

theorem node_value (op : U8) (a b : Pair) (z : BinaryJet) (u v du dv : ℚ)
    (hu : wordDecode a.1=some u) (hv : wordDecode b.1=some v)
    (hdu : wordDecode a.2=some du) (hdv : wordDecode b.2=some dv)
    (hp : nodePolicy op a b (some z)) :
    wordDecode z.value=some (valueModel op.val u v) ∧
    wordDecode z.tangent=some (tangentModel op.val u v du dv) := by
  unfold nodePolicy at hp
  unfold valueModel tangentModel
  split at hp
  next h =>
    obtain ⟨u',v',du',dv',h1,h2,h3,h4,_,hr,_⟩ :=
      (add_complete_refinement a.1 b.1 a.2 b.2).2.2.2 _ hp z rfl
    have e1 := Option.some.inj (h1.symm.trans hu)
    have e2 := Option.some.inj (h2.symm.trans hv)
    have e3 := Option.some.inj (h3.symm.trans hdu)
    have e4 := Option.some.inj (h4.symm.trans hdv)
    subst u'; subst v'; subst du'; subst dv'
    simpa only [h,ite_true,addModel] using And.intro hr.1 hr.2.1
  next h =>
    simp only [ite_eq_right h]
    split at hp
    next h' =>
      obtain ⟨u',v',du',dv',h1,h2,h3,h4,_,hr,_⟩ :=
        (sub_complete_refinement a.1 b.1 a.2 b.2).2.2.2 _ hp z rfl
      have e1 := Option.some.inj (h1.symm.trans hu)
      have e2 := Option.some.inj (h2.symm.trans hv)
      have e3 := Option.some.inj (h3.symm.trans hdu)
      have e4 := Option.some.inj (h4.symm.trans hdv)
      subst u'; subst v'; subst du'; subst dv'
      simpa only [h',ite_true,subModel] using And.intro hr.1 hr.2.1
    next h' =>
      obtain ⟨u',v',du',dv',h1,h2,h3,h4,_,hr,_⟩ :=
        (mul_complete_refinement a.1 b.1 a.2 b.2).2.2.2 _ hp z rfl
      have e1 := Option.some.inj (h1.symm.trans hu)
      have e2 := Option.some.inj (h2.symm.trans hv)
      have e3 := Option.some.inj (h3.symm.trans hdu)
      have e4 := Option.some.inj (h4.symm.trans hdv)
      subst u'; subst v'; subst du'; subst dv'
      simpa only [ite_eq_right h',mulModel] using And.intro hr.1 hr.2.1

/-- The same active A and x feed both rows, including repeated row indices. -/
noncomputable def rowLine (a x : Words) (rows : Nat) (r : Fin rows) (t : ℝ) : ℝ :=
  NativeExactMatvecCalculus.model
    (fun i j => matrixReal a x rows ActiveWord.value i j+t*matrixReal a x rows ActiveWord.direction i j)
    (fun j => vectorReal x ActiveWord.value j+t*vectorReal x ActiveWord.direction j) r

def realNode (op : Nat) (u v : ℝ) : ℝ := if op=0 then u+v else if op=1 then u-v else u*v

theorem graph_calculus (op : Nat) (f g : ℝ → ℝ) (u v du dv : ℚ)
    (hu : f 0=(u:ℝ)) (hv : g 0=(v:ℝ))
    (hf : HasDerivAt f (du:ℝ) 0) (hg : HasDerivAt g (dv:ℝ) 0) :
    (valueModel op u v : ℝ)=realNode op (f 0) (g 0) ∧
    HasDerivAt (fun t => realNode op (f t) (g t)) (tangentModel op u v du dv : ℝ) 0 := by
  by_cases h : op=0
  · refine ⟨?_,?_⟩
    · simp [valueModel,realNode,h,hu,hv]
    · simpa only [tangentModel,realNode,h,ite_true,Rat.cast_add] using hf.fun_add hg
  · by_cases h' : op=1
    · refine ⟨?_,?_⟩
      · simp [valueModel,realNode,h,h',hu,hv]
      · simpa [tangentModel,realNode,h,h'] using hf.fun_sub hg
    · refine ⟨?_,?_⟩
      · simp [valueModel,realNode,h,h',hu,hv]
      · simpa only [tangentModel,realNode,ite_eq_right h,ite_eq_right h',Rat.cast_mul,Rat.cast_add,hu,hv] using hf.fun_mul hg

def graphPost (a x : Words) (rows l r : Usize) (op : U8) (o : Option Pair) : Prop :=
  ∀ z, o=some z → ∃ hl : shape a.length rows.val x.length l.val,
    ∃ hr : shape a.length rows.val x.length r.val,
    op.val≤2 ∧
    wordDecode z.1=some (valueModel op.val (prefixV a x (l.val*x.length) x.length) (prefixV a x (r.val*x.length) x.length)) ∧
    wordDecode z.2=some (tangentModel op.val (prefixV a x (l.val*x.length) x.length) (prefixV a x (r.val*x.length) x.length)
      (prefixT a x (l.val*x.length) x.length) (prefixT a x (r.val*x.length) x.length)) ∧
    (valueModel op.val (prefixV a x (l.val*x.length) x.length) (prefixV a x (r.val*x.length) x.length) : ℝ)=
      realNode op.val (rowLine a x rows.val ⟨l.val,hl.1⟩ 0) (rowLine a x rows.val ⟨r.val,hr.1⟩ 0) ∧
    HasDerivAt (fun t => realNode op.val (rowLine a x rows.val ⟨l.val,hl.1⟩ t) (rowLine a x rows.val ⟨r.val,hr.1⟩ t))
      (tangentModel op.val (prefixV a x (l.val*x.length) x.length) (prefixV a x (r.val*x.length) x.length)
      (prefixT a x (l.val*x.length) x.length) (prefixT a x (r.val*x.length) x.length) : ℝ) 0

theorem graph_policy_value (a x : Words) (rows l r : Usize) (op : U8) (o : Option Pair)
    (hp : graphPolicy a x rows l r op o) : graphPost a x rows l r op o := by
  intro z hz
  subst o
  unfold graphPolicy at hp
  split at hp
  next hb =>
    obtain ⟨ol,hol,ho⟩ := hp
    cases ol with
    | none => contradiction
    | some u =>
      obtain ⟨orr,hor,ho'⟩ := ho
      cases orr with
      | none => contradiction
      | some v =>
        obtain ⟨oj,hoj,hj⟩ := ho'
        cases oj with
        | none => contradiction
        | some j =>
          have he : z=(j.value,j.tangent) := Option.some.inj hj
          subst z
          obtain ⟨hl,_,hlu,hld,hlv,hlt⟩ := row_policy_value a x rows l _ hol u rfl
          obtain ⟨hr,_,hru,hrd,hrv,hrt⟩ := row_policy_value a x rows r _ hor v rfl
          obtain ⟨hvalue,htan⟩ := node_value op u v j _ _ _ _ hlu hru hld hrd hoj
          refine ⟨hl,hr,hb,hvalue,htan,?_⟩
          apply graph_calculus
          · simpa [rowLine] using hlv.symm
          · simpa [rowLine] using hrv.symm
          · exact hlt
          · exact hrt
  next => contradiction

theorem graph_complete (a x : Words) (rows l r : Usize) (op : U8) :
    CompletePolicyRefinement (exact_matvec_binary a x rows l r op) (graphPolicy a x rows l r op) (graphPost a x rows l r op) := by
  apply complete_policy_refinement _ (graph_functional a x rows l r op)
  apply WP.spec_mono (graph_policy a x rows l r op)
  intro o ho
  exact ⟨ho,graph_policy_value a x rows l r op o ho⟩

end AxiomADResearch.NativeExactMatvecGraphProof
