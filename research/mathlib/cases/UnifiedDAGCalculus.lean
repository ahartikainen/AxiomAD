import UnifiedOperatorDAG

namespace AxiomADResearch.UnifiedCalculus

open UnifiedDAG
open OperatorJet (Jet Curve Valid jetAdd jetMul jetOps curveOps vmap)
open Staging (Coeff)

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

noncomputable def sourceCurve (d : Nat → Real) (x : Nat → Curve) (e : Coeff Real) : Curve :=
  fun t => MixedOperator.sourceJet d (fun i => x i t) e

/-- The actual coefficient jet evaluator implements the two derivatives of
its value along any valid curve. The parameter curves may themselves be
nonlinear; fixed data has zero derivative by construction. -/
theorem source_curve_valid (d : Nat → Real) (x : Nat → Curve) (hx : ∀ i, Valid (x i))
    (e : Coeff Real) : Valid (sourceCurve d x e) := by
  induction e with
  | lit v => intro t; exact ⟨hasDerivAt_const t v,hasDerivAt_const t 0⟩
  | data i => intro t; exact ⟨hasDerivAt_const t (d i),hasDerivAt_const t 0⟩
  | active i => exact hx i
  | add a b ha hb => intro t; exact ⟨(ha t).1.fun_add (hb t).1,(ha t).2.fun_add (hb t).2⟩
  | neg a ha => intro t; exact ⟨(ha t).1.fun_neg,(ha t).2.fun_neg⟩
  | mul a b ha hb =>
    intro t; constructor
    · exact (ha t).1.fun_mul (hb t).1
    · have h := ((ha t).2.fun_mul (hb t).1).fun_add ((ha t).1.fun_mul (hb t).2)
      convert h using 1
      · rfl
      · simp only [sourceCurve,MixedOperator.sourceJet,jetMul]; ring

noncomputable def denseCurves (d : Nat → Real) (x : Nat → Curve) (a : Fin m → Fin n → Coeff Real) :
    TypedOperator.Plan Curve m n :=
  .dense (Vector.ofFn fun i => Vector.ofFn fun j => sourceCurve d x (a i j))

noncomputable def curveAction (d : Nat → Real) (x : Nat → Curve) (a : Fin m → Fin n → Coeff Real)
    (v : Vector Curve n) : Vector Curve m := OperatorJet.run curveOps (denseCurves d x a) v

noncomputable def curveAdd (a b : Curve) : Curve := fun t => jetAdd (a t) (b t)

theorem curve_action_valid (d : Nat → Real) (x : Nat → Curve) (hx : ∀ i, Valid (x i))
    (a : Fin m → Fin n → Coeff Real) (v : Vector Curve n) (hv : ∀ j, Valid (v.get j))
    (i : Fin m) : Valid ((curveAction d x a v).get i) := by
  apply OperatorJet.run_valid _ _ v hv i
  intro i j
  simpa only [denseCurves,get_ofFn'] using source_curve_valid d x hx (a i j)

theorem curve_action_point (d : Nat → Real) (x : Nat → Curve) (a : Fin m → Fin n → Coeff Real)
    (v : Vector Curve n) (t : Real) : vmap (fun c => c t) (curveAction d x a v) =
      MixedOperator.referenceJet d a (fun i => x i t) (vmap (fun c => c t) v) := by
  rw [curveAction, OperatorJet.run_map curveOps jetOps (fun c : Curve => c t) ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩]
  apply Vector.ext; intro i hi
  change (OperatorJet.run jetOps (OperatorJet.mapPlan (fun c : Curve => c t) (denseCurves d x a))
      (vmap (fun c : Curve => c t) v)).get ⟨i,hi⟩ =
    (MixedOperator.referenceJet d a (fun i => x i t) (vmap (fun c : Curve => c t) v)).get ⟨i,hi⟩
  simp only [denseCurves,OperatorJet.mapPlan,OperatorJet.run,OperatorJet.dot,
    MixedOperator.referenceJet,get_ofFn',OperatorJet.vmap_get]
  congr 1
  funext j
  simp only [OperatorJet.vmap_get,get_ofFn',sourceCurve]

/-- Each typed register contains valid jets throughout the entire evaluation. -/
def ValidEnv (e : Env Curve Γ) : Prop := ∀ {n} (r : Ref Γ n) (j : Fin n), Valid ((e.get r).get j)

theorem execute_valid (act : Action M Curve)
    (ha : ∀ {m n} (a : M m n) (v : Vector Curve n), (∀ j, Valid (v.get j)) → ∀ i, Valid ((act a v).get i))
    (p : Program M Γ n) (e : Env Curve Γ) (he : ValidEnv e) (j : Fin n) :
    Valid ((execute act curveAdd p e).get j) := by
  induction p with
  | output r => exact he r j
  | bind i p ih =>
    apply ih (.cons (i.eval act curveAdd e) e) _ j
    intro n r k
    cases r with
    | there r => exact he r k
    | here =>
      cases i with
      | apply a r => exact ha a (e.get r) (he r) k
      | add r s =>
        simp only [Env.get,Instr.eval,addVec,get_ofFn']
        intro t
        exact ⟨(he r k t).1.fun_add (he s k t).1,(he r k t).2.fun_add (he s k t).2⟩

noncomputable def referenceCurve (d : Nat → Real) (x : Nat → Curve) (p : Source Real Γ n) (e : Env Curve Γ) : Vector Curve n :=
  execute (curveAction d x) curveAdd p e

theorem reference_curve_point (d : Nat → Real) (x : Nat → Curve) (p : Source Real Γ n) (e : Env Curve Γ) (t : Real) :
    vmap (fun c => c t) (referenceCurve d x p e) =
      referenceJet d (fun i => x i t) p (e.map (fun c => c t)) :=
  execute_map_values (fun c : Curve => c t) _ _ _ _ (fun a v => curve_action_point d x a v t) (fun _ _ => rfl) p e

private theorem env_map_comp (f : α → β) (g : β → γ) (e : Env α Γ) :
    (e.map f).map g = e.map (fun v => g (f v)) := by
  induction e with
  | nil => rfl
  | cons v es ih =>
    simp only [Env.map,ih]
    congr 1
    apply Vector.ext; intro i hi
    change (vmap g (vmap f v)).get ⟨i,hi⟩ = (vmap (fun a => g (f a)) v).get ⟨i,hi⟩
    simp only [OperatorJet.vmap_get]

/-- End-to-end exact-real theorem about the prepared DAG. Its executable
ordinary value has the first and second derivatives returned by its actual
jet interpreter, including derivatives of mixed active matrix entries. -/
theorem classical_second [DecidableEq Real] (budget ww sw : Nat) (d : Nat → Real)
    (x : Nat → Curve) (hx : ∀ i, Valid (x i)) (p : Source Real Γ n)
    (e : Env Curve Γ) (he : ValidEnv e) (j : Fin n) (t : Real) :
    let c := prepare budget ww sw d p
    let f := fun s => (run c (fun i => (x i s).value) (e.map (fun v => (v s).value))).get j
    let q := (runJet c (fun i => x i t) (e.map (fun v => v t))).get j
    HasDerivAt f q.first t ∧ HasDerivAt (deriv f) q.second t := by
  let c := prepare budget ww sw d p
  let g : Curve := (referenceCurve d x p e).get j
  have hg : Valid g := execute_valid _ (fun a v hv => curve_action_valid d x hx a v hv) p e he j
  have hj : ∀ s, (runJet c (fun i => x i s) (e.map (fun v => v s))).get j = g s := by
    intro s
    rw [show c = prepare budget ww sw d p from rfl,prepare_jet_sound]
    have h := congrArg (fun v => v.get j) (reference_curve_point d x p e s)
    exact h.symm.trans (OperatorJet.vmap_get _ _ _)
  have hf : ∀ s, (run c (fun i => (x i s).value) (e.map (fun v => (v s).value))).get j = (g s).value := by
    intro s
    have h := congrArg (fun v => v.get j) (run_jet_primal c (fun i => x i s) (e.map (fun v => v s)))
    rw [env_map_comp,OperatorJet.vmap_get,hj] at h
    exact h.symm
  dsimp only
  change HasDerivAt (fun s => (run c (fun i => (x i s).value) (e.map (fun v => (v s).value))).get j)
      ((runJet c (fun i => x i t) (e.map (fun v => v t))).get j).first t ∧ _
  have hfun : (fun s => (run c (fun i => (x i s).value) (e.map (fun v => (v s).value))).get j) = fun s => (g s).value := funext hf
  rw [hfun,hj]
  refine ⟨(hg t).1,?_⟩
  rw [show deriv (fun s => (g s).value) = fun s => (g s).first from funext (fun s => (hg s).1.deriv)]
  exact (hg t).2

end AxiomADResearch.UnifiedCalculus
