import CompilerCalculus

namespace AxiomADResearch.CompilerMixedCalculus

open UnifiedDAG
open OperatorJet (Jet Curve Valid jetAdd vmap)
open CompilerDAG (PreparedKernel)
open CompilerCalculus (Good GoodKernel GoodInstr Domain InstrDomain LocalDomain point val curveAction)
open CompilerMatrixTangents (DValid project)
open CompilerReverse (pullback pullbackJet addAtWith zeroWith backStep)
open UnifiedReverse (Result head tail)
open UnifiedCalculus (ValidEnv curveAdd)
open MixedPullback (pair)

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

def CotValid (r : Real → Env (Jet Real) Γ) : Prop :=
  ∀ {m} (ref : Ref Γ m) (j : Fin m), DValid (fun t => ((r t).get ref).get j)

def ParamValid (r : Real → MixedPullback.Gradient (Jet Real)) : Prop :=
  ∀ d t, HasDerivAt (fun s => pair (project Jet.value (r s)) d) (pair (project Jet.first (r t)) d) t

def ResultValid (r : Real → Result (Jet Real) Γ n) : Prop :=
  CotValid (fun t => (r t).inputs) ∧ ParamValid (fun t => (r t).params)

theorem zero_valid (Γ : List Nat) : CotValid (fun _ => zeroWith (MixedOperator.constant (0 : Real)) Γ) := by
  intro m ref j
  induction ref with
  | here => intro t; simp only [zeroWith,Env.get,get_ofFn']; exact hasDerivAt_const t 0
  | there ref ih => exact ih j

theorem add_at_valid (g : Real → Env (Jet Real) Γ) (hg : CotValid g)
    (r : Ref Γ n) (w : Vector Curve n) (hw : ∀ j, DValid (w.get j)) :
    CotValid (fun t => addAtWith jetAdd (g t) r (point t w)) := by
  induction r with
  | @here k ctx =>
    intro m q j t
    cases q with
    | here =>
      have h := (hg .here j t).fun_add (hw j t)
      have hh : ∀ (e : Env (Jet Real) (k::ctx)) (a : Vector (Jet Real) k),
          ((addAtWith jetAdd e Ref.here a).get Ref.here).get j = jetAdd ((e.get Ref.here).get j) (a.get j) := by
        intro e a; cases e; simp only [addAtWith,Env.get,addVec,get_ofFn']
      simpa only [hh,point,OperatorJet.vmap_get,jetAdd] using h
    | there q =>
      have hh : ∀ (e : Env (Jet Real) (k::ctx)) (a : Vector (Jet Real) k),
          (addAtWith jetAdd e Ref.here a).get (.there q) = e.get (.there q) := by intro e a; cases e; rfl
      simpa only [hh] using hg (.there q) j t
  | @there k m ctx r ih =>
    have ht : CotValid (fun t => tail (g t)) := by
      intro m q j
      have hh : ∀ (e : Env (Jet Real) (k::ctx)), (tail e).get q = e.get (.there q) := by intro e; cases e; rfl
      simpa only [hh] using hg (.there q) j
    have hb : CotValid (fun t => addAtWith jetAdd (tail (g t)) r (point t w)) := ih (fun t => tail (g t)) ht w hw
    intro m q j t
    cases q with
    | here =>
      have hh : ∀ (e : Env (Jet Real) (k::ctx)) (a : Vector (Jet Real) _),
          (addAtWith jetAdd e (.there r) a).get Ref.here = e.get Ref.here := by intro e a; cases e; rfl
      simpa only [hh] using hg .here j t
    | there q =>
      have hh : ∀ (e : Env (Jet Real) (k::ctx)) (a : Vector (Jet Real) _),
          (addAtWith jetAdd e (.there r) a).get (.there q) = (addAtWith jetAdd (tail e) r a).get q := by intro e a; cases e; rfl
      simpa only [hh] using hb q j t

noncomputable def pullCurve (x : Nat → Curve) (a : PreparedKernel Real m n) (v : Vector Curve n) (w : Vector Curve m) : Vector Curve n :=
  Vector.ofFn fun j t => (pullbackJet CompilerScalar.real (fun k => x k t) a (point t v) (point t w)).1.get j

theorem pull_curve_point (x : Nat → Curve) (a : PreparedKernel Real m n) (v : Vector Curve n) (w : Vector Curve m) (t : Real) :
    point t (pullCurve x a v w) = (pullbackJet CompilerScalar.real (fun k => x k t) a (point t v) (point t w)).1 := by
  apply Vector.ext; intro j hj
  change (point t (pullCurve x a v w)).get ⟨j,hj⟩ = _
  simp only [point,OperatorJet.vmap_get,pullCurve,get_ofFn']; rfl

theorem pull_curve_valid [DecidableEq Real] (x : Nat → Curve) (hx : ∀ i, Valid (x i))
    (a : PreparedKernel Real m n) (ha : GoodKernel a) (v : Vector Curve n) (w : Vector Curve m)
    (hv : ∀ j, Valid (v.get j)) (hw : ∀ j, DValid (w.get j)) (hd : LocalDomain a v) (j : Fin n) :
    DValid ((pullCurve x a v w).get j) := by
  intro t
  have hproj : ∀ s, ((pullCurve x a v w).get j s).value =
      (pullback CompilerScalar.real (fun k => (x k s).value) a (val s v) (val s w)).1.get j := by
    intro s
    have h := congrArg Prod.fst (CompilerReverse.pull_jet_primal CompilerScalar.real (fun k => x k s) a (point s v) (point s w))
    have he : ∀ {k} (q : Vector Curve k), vmap Jet.value (point s q) = val s q := by
      intro k q; apply Vector.ext; intro i hi
      change (vmap Jet.value (point s q)).get ⟨i,hi⟩ = (val s q).get ⟨i,hi⟩
      simp only [point,val,OperatorJet.vmap_get]
    rw [he,he] at h
    have h' := congrArg (fun z => z.get j) h
    simpa only [pullCurve,get_ofFn',OperatorJet.vmap_get] using h'
  rw [show (fun s => ((pullCurve x a v w).get j s).value) = _ from funext hproj]
  cases a with
  | matrix a =>
    rcases ha with ⟨budget,ww,sw,d,src,rfl⟩
    simpa only [pullCurve,get_ofFn',pullback,pullbackJet,point,val] using
      CompilerMatrixTangents.reverse_derivative budget ww sw d src x hx w hw j t
  | unary u _ =>
    have hs := CompilerScalar.slope_derivative u (fun s => (v.get j s).value) (v.get j t).first t (hv j t).1
      (CompilerCalculus.unary_domain u v hd j t)
    have h := (hw j t).fun_mul hs
    simp only [pullCurve,get_ofFn',pullback,pullbackJet,point,val,OperatorJet.vmap_get,CompilerScalar.pull]
    convert h using 1
    · simp only [CompilerScalar.pullTangent]; ring
  | copy _ => simpa only [pullCurve,get_ofFn',pullback,pullbackJet,point,val,OperatorJet.vmap_get] using hw j t
  | sum _ => simpa only [pullCurve,get_ofFn',pullback,pullbackJet,point,val,OperatorJet.vmap_get] using hw 0 t

theorem pull_params_valid (x : Nat → Curve) (hx : ∀ i, DValid (x i))
    (a : PreparedKernel Real m n) (v : Vector Curve n) (w : Vector Curve m)
    (hv : ∀ j, DValid (v.get j)) (hw : ∀ j, DValid (w.get j)) :
    ParamValid (fun t => (pullbackJet CompilerScalar.real (fun k => x k t) a (point t v) (point t w)).2) := by
  intro d t
  cases a with
  | matrix a =>
    have h := CompilerMatrixTangents.parameters_derivative a x hx v w hv hw d t
    have hh : ∀ {k} (v : Vector Curve k) (s : Real), vmap Jet.value (point s v) = val s v := by
      intro k v s; apply Vector.ext; intro j hj
      change (vmap Jet.value (point s v)).get ⟨j,hj⟩ = (val s v).get ⟨j,hj⟩
      simp only [point,val,OperatorJet.vmap_get]
    simp only [pullbackJet,CompilerMatrixTangents.parameters_jet_primal,hh]
    exact h
  | unary | sum | copy => simpa [pullbackJet,project,pair] using hasDerivAt_const t (0 : Real)

theorem params_append_valid (a b : Real → MixedPullback.Gradient (Jet Real)) (ha : ParamValid a) (hb : ParamValid b) :
    ParamValid (fun t => a t ++ b t) := by
  intro d t
  simpa only [CompilerMatrixTangents.project_append,MixedPullback.pair_append] using (ha d t).fun_add (hb d t)

noncomputable def curveVector (r : Real → Vector (Jet Real) n) : Vector Curve n := Vector.ofFn fun j t => (r t).get j

theorem curve_vector_point (r : Real → Vector (Jet Real) n) (t : Real) : point t (curveVector r) = r t := by
  apply Vector.ext; intro j hj
  change (point t (curveVector r)).get ⟨j,hj⟩ = _
  simp only [point,curveVector,OperatorJet.vmap_get,get_ofFn']; rfl

theorem back_valid [DecidableEq Real] (x : Nat → Curve) (hx : ∀ i, Valid (x i))
    (e : Env Curve Γ) (he : ValidEnv e) (i : Instr (PreparedKernel Real) Γ m) (hi : GoodInstr i) (hd : InstrDomain e i)
    (r : Real → Result (Jet Real) (m::Γ) n) (hr : ResultValid r) :
    ResultValid (fun t => backStep (pullbackJet CompilerScalar.real (fun k => x k t)) jetAdd (e.map (fun c => c t)) i (r t)) := by
  let w := curveVector (fun t => head (r t).inputs)
  let rest := fun t => tail (r t).inputs
  have hw : ∀ j, DValid (w.get j) := by
    intro j
    have hh : ∀ (a : Env (Jet Real) (m::Γ)), head a = a.get Ref.here := by intro a; cases a; rfl
    simpa only [w,curveVector,get_ofFn',hh] using hr.1 Ref.here j
  have hg : CotValid rest := by
    intro k q j
    have hh : ∀ (a : Env (Jet Real) (m::Γ)), (tail a).get q = a.get (.there q) := by intro a; cases a; rfl
    simpa only [rest,hh] using hr.1 (.there q) j
  have hhead : ∀ t, point t w = head (r t).inputs := curve_vector_point _
  cases i with
  | add a b =>
    constructor
    · have h : CotValid (fun t => addAtWith jetAdd (addAtWith jetAdd (rest t) a (point t w)) b (point t w)) :=
        add_at_valid _ (add_at_valid rest hg a w hw) b w hw
      intro k ref j
      simpa only [backStep,hhead,rest] using h ref j
    · exact hr.2
  | apply a ref =>
    constructor
    · have hp := pull_curve_valid x hx a hi (e.get ref) w (he ref) hw hd
      have h : CotValid (fun t => addAtWith jetAdd (rest t) ref (point t (pullCurve x a (e.get ref) w))) :=
        add_at_valid rest hg ref (pullCurve x a (e.get ref) w) hp
      simp only [pull_curve_point,hhead] at h
      intro k q j
      simpa only [backStep,env_map_get,rest,point] using h q j
    · have h := pull_params_valid x (fun k t => (hx k t).1) a (e.get ref) w (fun j t => (he ref j t).1) hw
      have h' := params_append_valid _ _ hr.2 h
      simp only [hhead] at h'
      simpa only [backStep,env_map_get,point] using h'

/-- The actual mixed reverse interpreter differentiates every input
cotangent and every paired parameter gradient of its ordinary reverse sweep. -/
theorem mixed_valid [DecidableEq Real] (x : Nat → Curve) (hx : ∀ i, Valid (x i)) (p : CompilerDAG.Prepared Real Γ n)
    (hp : Good p) (e : Env Curve Γ) (he : ValidEnv e) (hd : Domain x p e) (w : Vector Curve n) (hw : ∀ j, DValid (w.get j)) :
    ResultValid (fun t => CompilerReverse.mixed CompilerScalar.real (fun k => x k t) p (e.map (fun c => c t)) (point t w)) := by
  induction p with
  | output r =>
    constructor
    · exact add_at_valid _ (zero_valid _) r w hw
    · intro d t; simpa [CompilerReverse.mixed,CompilerReverse.runGeneric,project,pair] using hasDerivAt_const t (0 : Real)
  | bind i p ih =>
    let v := i.eval (curveAction x) curveAdd e
    have hv := CompilerCalculus.instr_valid x hx e he i hp.1 hd.1
    have h := ih hp.2 (.cons v e) (CompilerCalculus.cons_valid e he v hv) hd.2 w hw
    have hb := back_valid x hx e he i hp.1 hd.1 _ h
    simpa only [CompilerReverse.mixed,CompilerReverse.runGeneric,Env.map,v,
      CompilerReverse.instr_projection (fun c : Curve => c _) (curveAction x) _ curveAdd jetAdd
        (fun a z => CompilerCalculus.action_point x a z _) (fun _ _ => rfl)] using hb

/-- In particular, unit output seeds and straight parameter directions
recover classical Hessian-vector products without materializing a Hessian. -/
theorem parameter_hvp [DecidableEq Real] (x : Nat → Curve) (hx : ∀ i, Valid (x i)) (p : CompilerDAG.Prepared Real Γ n)
    (hp : Good p) (e : Env Curve Γ) (he : ValidEnv e) (hd : Domain x p e) (w : Vector Curve n) (hw : ∀ j, DValid (w.get j))
    (k : Nat) (t : Real) :
    HasDerivAt (fun s => MixedPullback.atParam (CompilerReverse.run CompilerScalar.real (fun i => (x i s).value)
      p (e.map (fun c => (c s).value)) (val s w)).params k)
      (MixedPullback.atParam (project Jet.first (CompilerReverse.mixed CompilerScalar.real (fun i => x i t)
        p (e.map (fun c => c t)) (point t w)).params) k) t := by
  have h := (mixed_valid x hx p hp e he hd w hw).2 (fun j => if j = k then 1 else 0) t
  have hf : ∀ s, project Jet.value (CompilerReverse.mixed CompilerScalar.real (fun i => x i s)
      p (e.map (fun c => c s)) (point s w)).params = (CompilerReverse.run CompilerScalar.real
        (fun i => (x i s).value) p (e.map (fun c => (c s).value)) (val s w)).params := by
    intro s
    have h := congrArg Result.params (CompilerReverse.mixed_primal CompilerScalar.real (fun i => x i s) p
      (e.map (fun c => c s)) (point s w))
    have hv : vmap Jet.value (point s w) = val s w := by
      apply Vector.ext; intro j hj
      change (vmap Jet.value (point s w)).get ⟨j,hj⟩ = (val s w).get ⟨j,hj⟩
      simp only [point,val,OperatorJet.vmap_get]
    simpa only [CompilerReverse.projectResult,CompilerCalculus.env_map_comp,hv] using h
  simpa only [hf,MixedPullback.pair_coordinate] using h

end AxiomADResearch.CompilerMixedCalculus
