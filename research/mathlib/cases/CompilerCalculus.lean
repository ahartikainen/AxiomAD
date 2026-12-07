import CompilerReverse

namespace AxiomADResearch.CompilerCalculus

open UnifiedDAG
open OperatorJet (Jet Curve Valid jetAdd vmap)
open CompilerDAG (PreparedKernel Kernel)
open UnifiedCalculus (ValidEnv curveAdd)
open CompilerMatrixTangents (DValid project)
open UnifiedReverse (Result head tail)
open MixedPullback (pair)

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

variable [DecidableEq Real]

/-- The only opaque prepared kernels admitted by the calculus theorem are
actual outputs of the certified mixed-matrix compiler. -/
def GoodKernel : PreparedKernel Real m n → Prop
  | .matrix a => ∃ budget ww sw d src, a = MixedOperator.compile budget ww sw d src
  | _ => True

def GoodInstr : Instr (PreparedKernel Real) Γ n → Prop
  | .apply a _ => GoodKernel a
  | .add _ _ => True

def Good : CompilerDAG.Prepared Real Γ n → Prop
  | .output _ => True
  | .bind i p => GoodInstr i ∧ Good p

theorem prepare_good (budget ww sw : Nat) (d : Nat → Real) (p : CompilerDAG.Source Real Γ n) :
    Good (CompilerDAG.prepare budget ww sw d p) := by
  induction p with
  | output r => trivial
  | bind i p ih =>
    refine ⟨?_,ih⟩
    cases i with
    | add r s => trivial
    | apply a r =>
      cases a with
      | matrix a => exact ⟨budget,ww,sw,d,a,rfl⟩
      | unary => trivial
      | sum => trivial
      | copy => trivial

theorem cse_good (p : CompilerDAG.Prepared Real Γ n) (hp : Good p)
    (memo : List (CompilerCSE.Entry (MixedOperator.Plan Real) Γ)) : Good (CompilerCSE.pass memo p) := by
  induction p with
  | output r => trivial
  | bind i p ih =>
    refine ⟨?_,ih hp.2 (CompilerCSE.extend memo i)⟩
    cases h : CompilerCSE.lookup memo i with
    | none => simpa [CompilerCSE.choose,h] using hp.1
    | some r => simp only [CompilerCSE.choose,h]; trivial

noncomputable def point (t : Real) (v : Vector Curve n) : Vector (Jet Real) n := vmap (fun c => c t) v
noncomputable def val (t : Real) (v : Vector Curve n) : Vector Real n := vmap (fun c => (c t).value) v

noncomputable def curveAction (x : Nat → Curve) : Action (PreparedKernel Real) Curve :=
  fun a v => Vector.ofFn fun i t => (CompilerDAG.jetAction CompilerScalar.real (fun k => x k t) a (point t v)).get i

omit [DecidableEq Real] in
theorem action_point (x : Nat → Curve) (a : PreparedKernel Real m n) (v : Vector Curve n) (t : Real) :
    point t (curveAction x a v) = CompilerDAG.jetAction CompilerScalar.real (fun k => x k t) a (point t v) := by
  apply Vector.ext; intro i hi
  change (point t (curveAction x a v)).get ⟨i,hi⟩ = _
  simp only [point,OperatorJet.vmap_get,curveAction,get_ofFn']
  rfl

def LocalDomain (a : PreparedKernel Real m n) (v : Vector Curve n) : Prop :=
  ∀ t, CompilerDAG.accepts CompilerScalar.real a (val t v) = true

def InstrDomain (e : Env Curve Γ) : Instr (PreparedKernel Real) Γ n → Prop
  | .apply a r => LocalDomain a (e.get r)
  | .add _ _ => True

/-- Entire-curve domain: every intermediate partial operation must remain
valid, including instructions whose results are unused. -/
noncomputable def Domain (x : Nat → Curve) : CompilerDAG.Prepared Real Γ n → Env Curve Γ → Prop
  | .output _,_ => True
  | .bind i p,e => InstrDomain e i ∧ Domain x p (.cons (i.eval (curveAction x) curveAdd e) e)

omit [DecidableEq Real] in
theorem unary_domain (u : CompilerScalar.Unary) (v : Vector Curve n) (hd : LocalDomain (.unary u n) v) (j : Fin n) (t : Real) :
    CompilerScalar.accept CompilerScalar.real u (v.get j t).value = true := by
  have h := hd t
  simp only [CompilerDAG.accepts,List.all_eq_true] at h
  simpa only [val,OperatorJet.vmap_get] using h j (List.mem_finRange j)

theorem action_valid (x : Nat → Curve) (hx : ∀ i, Valid (x i)) (a : PreparedKernel Real m n)
    (ha : GoodKernel a) (v : Vector Curve n) (hv : ∀ j, Valid (v.get j)) (hd : LocalDomain a v) (j : Fin m) :
    Valid ((curveAction x a v).get j) := by
  cases a with
  | matrix a =>
    rcases ha with ⟨budget,ww,sw,d,src,rfl⟩
    have he : (curveAction x (.matrix (MixedOperator.compile budget ww sw d src)) v).get j =
        (UnifiedCalculus.curveAction d x src v).get j := by
      funext t
      simp only [curveAction,get_ofFn',CompilerDAG.jetAction,CompilerDAG.action]
      rw [MixedOperator.compile_jet_sound]
      have h := congrArg (fun q => q.get j) (UnifiedCalculus.curve_action_point d x src v t)
      simpa only [point,OperatorJet.vmap_get] using h.symm
    rw [he]
    exact UnifiedCalculus.curve_action_valid d x hx src v hv j
  | unary u _ =>
    simp only [curveAction,get_ofFn',CompilerDAG.jetAction,CompilerDAG.action,point,OperatorJet.vmap_get]
    exact CompilerScalar.curve_valid u (v.get j) (hv j) (unary_domain u v hd j)
  | copy _ => simpa only [curveAction,get_ofFn',CompilerDAG.jetAction,CompilerDAG.action,point,OperatorJet.vmap_get] using hv j
  | sum _ =>
    intro t; constructor
    · simp only [curveAction,get_ofFn',CompilerDAG.jetAction,CompilerDAG.action,CompilerDAG.sumJet,CompilerDAG.vsum,point]
      exact CompilerMatrixTangents.list_sum_derivative _ _ _ _ (fun i _ => by simpa only [OperatorJet.vmap_get] using (hv i t).1)
    · simp only [curveAction,get_ofFn',CompilerDAG.jetAction,CompilerDAG.action,CompilerDAG.sumJet,CompilerDAG.vsum,point]
      exact CompilerMatrixTangents.list_sum_derivative _ _ _ _ (fun i _ => by simpa only [OperatorJet.vmap_get] using (hv i t).2)

theorem instr_valid (x : Nat → Curve) (hx : ∀ i, Valid (x i)) (e : Env Curve Γ) (he : ValidEnv e)
    (i : Instr (PreparedKernel Real) Γ m) (hi : GoodInstr i) (hd : InstrDomain e i) :
    ∀ j, Valid ((i.eval (curveAction x) curveAdd e).get j) := by
  intro j
  cases i with
  | apply a r => exact action_valid x hx a hi (e.get r) (he r) hd j
  | add r s =>
    simp only [Instr.eval,addVec,get_ofFn']
    intro t; exact ⟨(he r j t).1.fun_add (he s j t).1,(he r j t).2.fun_add (he s j t).2⟩

omit [DecidableEq Real] in
theorem cons_valid (e : Env Curve Γ) (he : ValidEnv e) (v : Vector Curve m) (hv : ∀ j, Valid (v.get j)) :
    ValidEnv (.cons v e) := by
  intro n r j
  cases r with
  | here => exact hv j
  | there r => exact he r j

theorem execute_valid (x : Nat → Curve) (hx : ∀ i, Valid (x i)) (p : CompilerDAG.Prepared Real Γ n)
    (hp : Good p) (e : Env Curve Γ) (he : ValidEnv e) (hd : Domain x p e) (j : Fin n) :
    Valid ((execute (curveAction x) curveAdd p e).get j) := by
  induction p with
  | output r => exact he r j
  | bind i p ih =>
    exact ih hp.2 _ (cons_valid e he _ (instr_valid x hx e he i hp.1 hd.1)) hd.2 j

omit [DecidableEq Real] in
theorem execute_point (x : Nat → Curve) (p : CompilerDAG.Prepared Real Γ n) (e : Env Curve Γ) (t : Real) :
    point t (execute (curveAction x) curveAdd p e) =
      CompilerDAG.runJet CompilerScalar.real (fun k => x k t) p (e.map (fun c => c t)) :=
  execute_map_values (fun c : Curve => c t) _ _ _ _ (fun a v => action_point x a v t) (fun _ _ => rfl) p e

omit [DecidableEq Real] in
theorem env_map_comp (f : α → β) (g : β → γ) (e : Env α Γ) : (e.map f).map g = e.map (fun a => g (f a)) := by
  induction e with
  | nil => rfl
  | cons v e ih =>
    simp only [Env.map,ih]
    congr 1
    apply Vector.ext; intro i hi
    change (vmap g (vmap f v)).get ⟨i,hi⟩ = _
    simp only [OperatorJet.vmap_get]
    exact (OperatorJet.vmap_get (fun a => g (f a)) v ⟨i,hi⟩).symm

omit [DecidableEq Real] in
theorem domain_admissible (x : Nat → Curve) (p : CompilerDAG.Prepared Real Γ n) (e : Env Curve Γ) (hd : Domain x p e) (t : Real) :
    CompilerDAG.admissible (CompilerDAG.jetAction CompilerScalar.real (fun k => x k t)) jetAdd
      (fun a v => CompilerDAG.accepts CompilerScalar.real a (vmap Jet.value v)) p (e.map (fun c => c t)) := by
  induction p with
  | output r => trivial
  | bind i p ih =>
    refine ⟨?_,?_⟩
    · cases i with
      | add r s => rfl
      | apply a r =>
        have h := hd.1 t
        simpa only [CompilerDAG.instrGuard,env_map_get,val,point,OperatorJet.vmap_get] using
          (show CompilerDAG.accepts CompilerScalar.real a (vmap Jet.value (vmap (fun c => c t) (e.get r))) = true from by
            convert h using 2
            apply Vector.ext; intro k hk
            change (vmap Jet.value (point t (e.get r))).get ⟨k,hk⟩ = _
            simp only [val,point,OperatorJet.vmap_get]
            exact (OperatorJet.vmap_get (fun c : Curve => (c t).value) (e.get r) ⟨k,hk⟩).symm)
    · have h := ih _ hd.2
      simp only [Env.map,CompilerReverse.instr_projection (fun c : Curve => c t) (curveAction x)
        (CompilerDAG.jetAction CompilerScalar.real (fun k => x k t)) curveAdd jetAdd
        (fun a v => action_point x a v t) (fun _ _ => rfl)] at h
      exact h

/-- Classical first and second derivatives of the actual nonlinear prepared
DAG. No formal differentiation of a separate symbolic expression is used. -/
theorem classical_second (x : Nat → Curve) (hx : ∀ i, Valid (x i)) (p : CompilerDAG.Prepared Real Γ n)
    (hp : Good p) (e : Env Curve Γ) (he : ValidEnv e) (hd : Domain x p e) (j : Fin n) (t : Real) :
    let f := fun s => (CompilerDAG.run CompilerScalar.real (fun k => (x k s).value) p (e.map (fun c => (c s).value))).get j
    let q := (CompilerDAG.runJet CompilerScalar.real (fun k => x k t) p (e.map (fun c => c t))).get j
    HasDerivAt f q.first t ∧ HasDerivAt (deriv f) q.second t := by
  let g : Curve := (execute (curveAction x) curveAdd p e).get j
  have hg : Valid g := execute_valid x hx p hp e he hd j
  have hj : ∀ s, (CompilerDAG.runJet CompilerScalar.real (fun k => x k s) p (e.map (fun c => c s))).get j = g s := by
    intro s
    have h := congrArg (fun v => v.get j) (execute_point x p e s)
    exact h.symm.trans (OperatorJet.vmap_get _ _ _)
  have hf : (fun s => (CompilerDAG.run CompilerScalar.real (fun k => (x k s).value) p (e.map (fun c => (c s).value))).get j) = fun s => (g s).value := by
    funext s
    have h := congrArg (fun v => v.get j) (CompilerDAG.run_jet_value CompilerScalar.real (fun k => x k s) p (e.map (fun c => c s)))
    rw [env_map_comp,OperatorJet.vmap_get,hj] at h
    exact h.symm
  dsimp only
  rw [hf,hj]
  refine ⟨(hg t).1,?_⟩
  rw [show deriv (fun s => (g s).value) = fun s => (g s).first from funext (fun s => (hg s).1.deriv)]
  exact (hg t).2

end AxiomADResearch.CompilerCalculus
