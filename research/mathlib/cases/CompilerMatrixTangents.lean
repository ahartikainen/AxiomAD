import CompilerNonlinearDAG

namespace AxiomADResearch.CompilerMatrixTangents

open OperatorJet (Jet Curve jetAdd jetMul jetOps vmap sumTerms)
open MixedOperator (constant jetNeg residualJet)
open MixedPullback (Tape Gradient pair)
open Staging (Residual)
variable {K : Type} [Field K]

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

/-- A dual-valued coefficient tape reuses both value and tangent of every
child. No Field instance on dual numbers is needed (they are not a field). -/
def tapeJet (x : Nat → Jet K) : Residual K → Tape (Jet K)
  | .lit v => .lit (constant v)
  | .active i => .active i (x i)
  | .add a b => let u := tapeJet x a; let v := tapeJet x b; .add (jetAdd u.value v.value) u v
  | .mul a b => let u := tapeJet x a; let v := tapeJet x b; .mul (jetMul u.value v.value) u v
  | .neg a => let u := tapeJet x a; .neg (jetNeg u.value) u

def backJet : Tape (Jet K) → Jet K → Gradient (Jet K)
  | .lit _,_ => []
  | .active i _,w => [(i,w)]
  | .add _ a b,w => backJet a w ++ backJet b w
  | .mul _ a b,w => backJet a (jetMul w b.value) ++ backJet b (jetMul w a.value)
  | .neg _ a,w => backJet a (jetNeg w)

def project (f : α → β) (g : Gradient α) : Gradient β := g.map fun p => (p.1,f p.2)

theorem project_append (f : α → β) (g h : Gradient α) :
    project f (g++h) = project f g ++ project f h := by simp [project]

theorem project_flatMap (f : α → β) (l : List γ) (g : γ → Gradient α) :
    project f (l.flatMap g) = l.flatMap (fun a => project f (g a)) := by
  simp [project,List.map_flatMap]

theorem tape_jet_value (x : Nat → Jet K) (e : Residual K) :
    (tapeJet x e).value = residualJet x e := by
  induction e <;> simp_all [tapeJet,Tape.value,residualJet]

theorem back_jet_primal (x : Nat → Jet K) (e : Residual K) (w : Jet K) :
    project Jet.value (backJet (tapeJet x e) w) =
      MixedPullback.back (MixedPullback.tape (fun i => (x i).value) e) w.value := by
  induction e generalizing w with
  | lit v => rfl
  | active i => rfl
  | add a b ha hb => simp only [tapeJet,backJet,project_append,ha,hb,MixedPullback.tape,MixedPullback.back]
  | mul a b ha hb =>
    simp only [tapeJet,backJet,project_append,ha,hb,MixedPullback.tape,MixedPullback.back,
      tape_jet_value,jetMul,MixedOperator.residual_primal,MixedPullback.tape_value]
  | neg a ha => simp only [tapeJet,backJet,ha,MixedPullback.tape,MixedPullback.back,jetNeg]

def parametersJet (p : MixedOperator.Plan K m n) (x : Nat → Jet K)
    (v : Vector (Jet K) n) (w : Vector (Jet K) m) : Gradient (Jet K) :=
  (List.finRange m).flatMap fun i => (p.activeRows.get i).flatMap fun a =>
    backJet (tapeJet x a.2) (jetMul (w.get i) (v.get a.1))

theorem parameters_jet_primal (p : MixedOperator.Plan K m n) (x : Nat → Jet K)
    (v : Vector (Jet K) n) (w : Vector (Jet K) m) :
    project Jet.value (parametersJet p x v w) =
      MixedPullback.parameters p (fun i => (x i).value) (vmap Jet.value v) (vmap Jet.value w) := by
  simp only [parametersJet,MixedPullback.parameters,project_flatMap,
    back_jet_primal,jetMul,OperatorJet.vmap_get]

/-- Apply the fixed transpose to each component, then add active column
jets. Both transpose work and coefficient tangents use the prepared kernel. -/
def reverseJet (p : MixedOperator.Plan K m n) (x : Nat → Jet K) (w : Vector (Jet K) m) : Vector (Jet K) n :=
  let a := FixedCompiler.reverse p.fixedKernel (vmap Jet.value w)
  let b := FixedCompiler.reverse p.fixedKernel (vmap Jet.first w)
  let c := FixedCompiler.reverse p.fixedKernel (vmap Jet.second w)
  Vector.ofFn fun j => jetAdd ⟨a.get j,b.get j,c.get j⟩ (MixedOperator.rowJet (p.activeCols.get j) x w)

private theorem row_value (r : List (Fin n × Residual K)) (x : Nat → Jet K) (v : Vector (Jet K) n) :
    (MixedOperator.rowJet r x v).value = MixedOperator.rowValue r (fun i => (x i).value) (vmap Jet.value v) := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    change (jetAdd (jetMul (residualJet x p.2) (v.get p.1)) (MixedOperator.rowJet r x v)).value = _
    simp only [jetAdd,jetMul,MixedOperator.residual_primal,OperatorJet.vmap_get,ih,MixedOperator.rowValue,List.foldr_cons]

theorem reverse_jet_primal (p : MixedOperator.Plan K m n) (x : Nat → Jet K) (w : Vector (Jet K) m) :
    vmap Jet.value (reverseJet p x w) = MixedOperator.reverse p (fun i => (x i).value) (vmap Jet.value w) := by
  apply Vector.ext; intro j hj
  change (vmap Jet.value (reverseJet p x w)).get ⟨j,hj⟩ = (MixedOperator.reverse p _ _).get ⟨j,hj⟩
  simp only [reverseJet,MixedOperator.reverse,OperatorJet.vmap_get,get_ofFn',jetAdd,row_value]

private theorem list_dot (a b : Fin n → K) :
    ((List.finRange n).map fun j => a j*b j).sum = dotProduct a b := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  rfl

private theorem constant_sum (a : Fin n → K) (v : Vector (Jet K) n) (js : List (Fin n)) :
    sumTerms jetOps (fun j => constant (a j)) v.get js =
      ⟨(js.map (fun j => a j*(v.get j).value)).sum,
       (js.map (fun j => a j*(v.get j).first)).sum,
       (js.map (fun j => a j*(v.get j).second)).sum⟩ := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [sumTerms,List.foldr_cons,jetOps] at ih ⊢
    rw [ih]
    apply MixedOperator.jet_ext <;> simp [jetAdd,jetMul,constant]

/-- The actual prepared transpose jet equals the independent dense
transpose source interpretation, including the derivative of active entries. -/
theorem reverse_jet_compiled [DecidableEq K] (budget ww sw : Nat) (d : Nat → K)
    (a : Fin m → Fin n → Staging.Coeff K) (x : Nat → Jet K) (w : Vector (Jet K) m) :
    reverseJet (MixedOperator.compile budget ww sw d a) x w =
      MixedOperator.referenceJet d (fun j i => a i j) x w := by
  let p := Staging.stageMatrix d a
  let f : Matrix (Fin m) (Fin n) K := fun i j => MixedOperator.fixedPart ((p.get i).get j)
  let c := MixedOperator.chooseFixed budget ww sw f
  apply Vector.ext; intro j hj
  let k : Fin n := ⟨j,hj⟩
  change (reverseJet (MixedOperator.prepare budget ww sw p) x w).get k = _
  simp only [reverseJet,MixedOperator.prepare,get_ofFn']
  change jetAdd ⟨(FixedCompiler.reverse c.kernel (vmap Jet.value w)).get k,
      (FixedCompiler.reverse c.kernel (vmap Jet.first w)).get k,
      (FixedCompiler.reverse c.kernel (vmap Jet.second w)).get k⟩
    (MixedOperator.rowJet (MixedOperator.entries (fun i => (p.get i).get k) (List.finRange m)) x w) = _
  rw [c.adjoint _,c.adjoint _,c.adjoint _]
  have hf : (⟨(f.transpose.mulVec (vmap Jet.value w).get) k,
      (f.transpose.mulVec (vmap Jet.first w).get) k,
      (f.transpose.mulVec (vmap Jet.second w).get) k⟩ : Jet K) =
      sumTerms jetOps (fun i => constant (MixedOperator.fixedPart ((p.get i).get k))) w.get (List.finRange m) := by
    rw [constant_sum]
    apply MixedOperator.jet_ext <;> simp only [Matrix.mulVec,list_dot] <;> congr 1 <;> funext i <;> simp
  rw [hf,MixedOperator.row_split]
  change sumTerms jetOps (fun i => residualJet x ((p.get i).get k)) w.get (List.finRange m) =
    (MixedOperator.referenceJet d (fun j i => a i j) x w).get k
  simp only [MixedOperator.referenceJet,get_ofFn']
  congr 1
  funext i
  simp only [p,Staging.stageMatrix,get_ofFn',MixedOperator.stage_jet]

/-- First-order curve contract. The second component of reverse jets is not
used: we are differentiating the gradient, not claiming third derivatives. -/
def DValid (c : Curve) : Prop := ∀ t, HasDerivAt (fun s => (c s).value) (c t).first t

theorem mul_valid (a b : Curve) (ha : DValid a) (hb : DValid b) : DValid (fun s => jetMul (a s) (b s)) := by
  intro t; exact (ha t).fun_mul (hb t)

theorem neg_valid (a : Curve) (ha : DValid a) : DValid (fun s => jetNeg (a s)) := by
  intro t; exact (ha t).fun_neg

theorem residual_valid (x : Nat → Curve) (hx : ∀ i, DValid (x i)) (e : Residual Real) :
    DValid (fun s => residualJet (fun i => x i s) e) := by
  induction e with
  | lit v => intro t; exact hasDerivAt_const t v
  | active i => exact hx i
  | add a b ha hb => intro t; exact (ha t).fun_add (hb t)
  | mul a b ha hb => exact mul_valid _ _ ha hb
  | neg a ha => exact neg_valid _ ha

theorem list_sum_derivative (l : List α) (f : α → Real → Real) (df : α → Real) (t : Real)
    (h : ∀ a ∈ l, HasDerivAt (f a) (df a) t) :
    HasDerivAt (fun s => (l.map (fun a => f a s)).sum) (l.map df).sum t := by
  induction l with
  | nil => simpa using hasDerivAt_const t (0 : Real)
  | cons a rest ih =>
    have ha := h a (by simp)
    have hb := ih (fun b hb => h b (by simp [hb]))
    simpa only [List.map_cons,List.sum_cons] using ha.fun_add hb

theorem pair_jet_append (a b : Gradient (Jet K)) (f : Jet K → K) (d : Nat → K) :
    pair (project f (a++b)) d = pair (project f a) d + pair (project f b) d := by
  simp only [project,List.map_append,MixedPullback.pair_append]

/-- Differentiate the *actual* coefficient pullback along a parameter/seed
curve, paired against any fixed direction. Unit directions give coordinates. -/
theorem coefficient_pull_derivative (x : Nat → Curve) (hx : ∀ i, DValid (x i))
    (e : Residual Real) (w : Curve) (hw : DValid w) (d : Nat → Real) (t : Real) :
    HasDerivAt (fun s => pair (MixedPullback.back (MixedPullback.tape (fun i => (x i s).value) e) (w s).value) d)
      (pair (project Jet.first (backJet (tapeJet (fun i => x i t) e) (w t))) d) t := by
  induction e generalizing w with
  | lit v => simpa [tapeJet,backJet,MixedPullback.tape,MixedPullback.back,project,pair] using hasDerivAt_const t (0 : Real)
  | active i =>
    simpa [tapeJet,backJet,MixedPullback.tape,MixedPullback.back,project,pair] using (hw t).mul_const (d i)
  | add a b ha hb =>
    simpa only [tapeJet,backJet,MixedPullback.tape,MixedPullback.back,MixedPullback.pair_append,pair_jet_append] using
      (ha w hw).fun_add (hb w hw)
  | mul a b ha hb =>
    let wa : Curve := fun s => jetMul (w s) (residualJet (fun i => x i s) b)
    let wb : Curve := fun s => jetMul (w s) (residualJet (fun i => x i s) a)
    have hwa := mul_valid w _ hw (residual_valid x hx b)
    have hwb := mul_valid w _ hw (residual_valid x hx a)
    have h := (ha wa hwa).fun_add (hb wb hwb)
    simpa only [wa,wb,jetMul,MixedOperator.residual_primal,MixedPullback.tape_value,tapeJet,backJet,
      tape_jet_value,MixedPullback.tape,MixedPullback.back,MixedPullback.pair_append,pair_jet_append] using h
  | neg a ha =>
    have h := ha (fun s => jetNeg (w s)) (neg_valid w hw)
    simpa only [jetNeg,tapeJet,backJet,MixedPullback.tape,MixedPullback.back] using h

theorem pair_jet_flatMap {α : Type} (l : List α) (f : α → Gradient (Jet K)) (d : Nat → K) :
    pair (project Jet.first (l.flatMap f)) d = (l.map fun a => pair (project Jet.first (f a)) d).sum := by
  rw [project_flatMap, MixedPullback.pair_flatMap]

/-- The actual active-entry derivative contributions for a prepared matrix.
This contract does not need the matrix recognizer's validity hypothesis. -/
theorem parameters_derivative (p : MixedOperator.Plan Real m n) (x : Nat → Curve) (hx : ∀ i, DValid (x i))
    (v : Vector Curve n) (w : Vector Curve m) (hv : ∀ j, DValid (v.get j)) (hw : ∀ i, DValid (w.get i))
    (d : Nat → Real) (t : Real) :
    HasDerivAt (fun s => pair (MixedPullback.parameters p (fun i => (x i s).value)
      (vmap (fun c : Curve => (c s).value) v) (vmap (fun c : Curve => (c s).value) w)) d)
      (pair (project Jet.first (parametersJet p (fun i => x i t) (vmap (fun c : Curve => c t) v)
        (vmap (fun c : Curve => c t) w))) d) t := by
  simp only [MixedPullback.parameters,parametersJet,MixedPullback.pair_flatMap,pair_jet_flatMap,OperatorJet.vmap_get]
  apply list_sum_derivative
  intro i _
  apply list_sum_derivative
  intro a _
  exact coefficient_pull_derivative x hx a.2 (fun s => jetMul (w.get i s) (v.get a.1 s)) (mul_valid _ _ (hw i) (hv a.1)) d t

private theorem sum_terms_first (a b : Fin n → Jet K) (js : List (Fin n)) :
    (sumTerms jetOps a b js).first = (js.map fun j => (jetMul (a j) (b j)).first).sum := by
  induction js with
  | nil => rfl
  | cons j rest ih =>
    change (jetMul (a j) (b j)).first + (sumTerms jetOps a b rest).first = _
    rw [ih,List.map_cons,List.sum_cons]

/-- The transpose jet of a compiler-produced matrix differentiates the
actual structured transpose action along the same curve. -/
theorem reverse_derivative [DecidableEq Real] (budget ww sw : Nat) (d : Nat → Real)
    (a : Fin m → Fin n → Staging.Coeff Real) (x : Nat → Curve) (hx : ∀ i, OperatorJet.Valid (x i))
    (w : Vector Curve m) (hw : ∀ i, DValid (w.get i)) (j : Fin n) (t : Real) :
    HasDerivAt (fun s => (MixedOperator.reverse (MixedOperator.compile budget ww sw d a)
      (fun i => (x i s).value) (vmap (fun c : Curve => (c s).value) w)).get j)
      ((reverseJet (MixedOperator.compile budget ww sw d a) (fun i => x i t)
        (vmap (fun c : Curve => c t) w)).get j).first t := by
  rw [reverse_jet_compiled]
  have hf : (fun s => (MixedOperator.reverse (MixedOperator.compile budget ww sw d a)
      (fun i => (x i s).value) (vmap (fun c : Curve => (c s).value) w)).get j) =
    fun s => ((List.finRange m).map fun i => Staging.eval d (fun k => (x k s).value) (a i j) * (w.get i s).value).sum := by
    funext s
    rw [MixedOperator.compile_reverse_sound]
    simp only [Matrix.mulVec,← list_dot,Matrix.transpose_apply,Matrix.of_apply,OperatorJet.vmap_get]
  rw [hf]
  simp only [MixedOperator.referenceJet,get_ofFn',sum_terms_first,OperatorJet.vmap_get]
  apply list_sum_derivative
  intro i _
  have h := ((UnifiedCalculus.source_curve_valid d x hx (a i j) t).1).fun_mul (hw i t)
  simpa only [UnifiedCalculus.sourceCurve,MixedOperator.source_primal,jetMul] using h

#eval do
  let a : Fin 2 → Fin 2 → Staging.Coeff ℚ := fun i j => if i = j then .active i.val else .data 0
  let p := MixedOperator.compile 2 1 1 (fun _ => 1) a
  let x : Nat → Jet ℚ := fun i => ⟨i+2,1,0⟩
  let w : Vector (Jet ℚ) 2 := #v[⟨3,5,0⟩,⟨4,6,0⟩]
  let v : Vector (Jet ℚ) 2 := #v[⟨2,3,0⟩,⟨1,2,0⟩]
  let r := reverseJet p x w
  unless (vmap Jet.value r).toList == [10,15] && (vmap Jet.first r).toList == [19,27] do
    throw (IO.userError "transpose dual jet")
  let g := parametersJet p x v w
  unless MixedPullback.atParam (project Jet.value g) 0 == 6 && MixedPullback.atParam (project Jet.first g) 0 == 19 &&
      MixedPullback.atParam (project Jet.value g) 1 == 4 && MixedPullback.atParam (project Jet.first g) 1 == 14 do
    throw (IO.userError "active coefficient pull tangent")
  IO.println "PASS prepared matrix pullback tangent fixtures"

end AxiomADResearch.CompilerMatrixTangents
