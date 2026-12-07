import FixedActiveStaging
import SecondOrderOperator

namespace AxiomADResearch.MixedOperator

open OperatorJet (Jet jetAdd jetMul jetOps sumTerms vmap)
open Staging (Coeff Residual residualEval stage)
variable {K : Type} [Field K] {m n : Nat}

omit [Field K] in
@[ext] theorem jet_ext (a b : Jet K) (h0 : a.value = b.value)
    (h1 : a.first = b.first) (h2 : a.second = b.second) : a = b := by
  cases a; cases b; simp_all

def constant (a : K) : Jet K := ⟨a,0,0⟩
def jetNeg (a : Jet K) : Jet K := ⟨-a.value,-a.first,-a.second⟩

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

private theorem add_zero_left (a : Jet K) : jetAdd (constant 0) a = a := by
  ext <;> simp [jetAdd,constant]
private theorem add_zero_right (a : Jet K) : jetAdd a (constant 0) = a := by
  ext <;> simp [jetAdd,constant]
private theorem zero_mul_jet (a : Jet K) : jetMul (constant 0) a = constant 0 := by
  ext <;> simp [jetMul,constant]
private theorem add_reassociate (a b c d : Jet K) :
    jetAdd (jetAdd a b) (jetAdd c d) = jetAdd (jetAdd a c) (jetAdd b d) := by
  ext <;> simp only [jetAdd] <;> ring
private theorem add_assoc_jet (a b c : Jet K) :
    jetAdd (jetAdd a b) c = jetAdd a (jetAdd b c) := by
  ext <;> simp only [jetAdd] <;> ring
private theorem add_swap_jet (a b c : Jet K) :
    jetAdd a (jetAdd b c) = jetAdd b (jetAdd a c) := by
  ext <;> simp only [jetAdd] <;> ring

def residualJet (x : Nat → Jet K) : Residual K → Jet K
  | .lit v => constant v
  | .active i => x i
  | .add a b => jetAdd (residualJet x a) (residualJet x b)
  | .mul a b => jetMul (residualJet x a) (residualJet x b)
  | .neg a => jetNeg (residualJet x a)

def sourceJet (d : Nat → K) (x : Nat → Jet K) : Coeff K → Jet K
  | .lit v => constant v
  | .data i => constant (d i)
  | .active i => x i
  | .add a b => jetAdd (sourceJet d x a) (sourceJet d x b)
  | .mul a b => jetMul (sourceJet d x a) (sourceJet d x b)
  | .neg a => jetNeg (sourceJet d x a)

private theorem smart_add_jet (x : Nat → Jet K) (a b : Residual K) :
    residualJet x (Staging.smartAdd a b) = jetAdd (residualJet x a) (residualJet x b) := by
  cases a <;> cases b <;> try rfl
  ext <;> simp [Staging.smartAdd,residualJet,constant,jetAdd]
private theorem smart_mul_jet (x : Nat → Jet K) (a b : Residual K) :
    residualJet x (Staging.smartMul a b) = jetMul (residualJet x a) (residualJet x b) := by
  cases a <;> cases b <;> try rfl
  ext <;> simp [Staging.smartMul,residualJet,constant,jetMul]
private theorem smart_neg_jet (x : Nat → Jet K) (a : Residual K) :
    residualJet x (Staging.smartNeg a) = jetNeg (residualJet x a) := by
  cases a <;> try rfl
  ext <;> simp [Staging.smartNeg,residualJet,constant,jetNeg]

theorem stage_jet (d : Nat → K) (x : Nat → Jet K) (e : Coeff K) :
    residualJet x (stage d e) = sourceJet d x e := by
  induction e <;> simp_all [stage,sourceJet,residualJet,smart_add_jet,smart_mul_jet,smart_neg_jet]

theorem residual_primal (x : Nat → Jet K) (e : Residual K) :
    (residualJet x e).value = residualEval (fun i => (x i).value) e := by
  induction e <;> simp_all [residualJet,residualEval,constant,jetAdd,jetMul,jetNeg]

theorem source_primal (d : Nat → K) (x : Nat → Jet K) (e : Coeff K) :
    (sourceJet d x e).value = Staging.eval d (fun i => (x i).value) e := by
  rw [← stage_jet, residual_primal, Staging.stage_sound]

/-- Fixed literal entries are separated from the residual before recognizing
structure. No active value is evaluated at preparation time. -/
def fixedPart : Residual K → K
  | .lit v => v
  | _ => 0

omit [Field K] in
def entries (r : Fin n → Residual K) (js : List (Fin n)) : List (Fin n × Residual K) :=
  js.filterMap fun j => match r j with
    | .lit _ => none
    | e => some (j,e)

def rowJet (r : List (Fin n × Residual K)) (x : Nat → Jet K) (v : Vector (Jet K) n) : Jet K :=
  r.foldr (fun p s => jetAdd (jetMul (residualJet x p.2) (v.get p.1)) s) (constant 0)

def rowValue (r : List (Fin n × Residual K)) (x : Nat → K) (v : Vector K n) : K :=
  r.foldr (fun p s => residualEval x p.2 * v.get p.1 + s) 0

private theorem row_value (r : List (Fin n × Residual K)) (x : Nat → Jet K) (v : Vector (Jet K) n) :
    (rowJet r x v).value = rowValue r (fun i => (x i).value) (vmap Jet.value v) := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    change (jetAdd (jetMul (residualJet x p.2) (v.get p.1)) (rowJet r x v)).value =
      residualEval (fun i => (x i).value) p.2 * (vmap Jet.value v).get p.1 + rowValue r _ _
    simp only [jetAdd,jetMul,residual_primal,OperatorJet.vmap_get,ih]

/-- The active row plus the fixed row is the original row, componentwise
for arbitrary input jets (including active matrix coefficients). -/
theorem row_split (r : Fin n → Residual K) (js : List (Fin n))
    (x : Nat → Jet K) (v : Vector (Jet K) n) :
    jetAdd (sumTerms jetOps (fun j => constant (fixedPart (r j))) v.get js)
      (rowJet (entries r js) x v) = sumTerms jetOps (fun j => residualJet x (r j)) v.get js := by
  induction js with
  | nil => exact add_zero_left _
  | cons j js ih =>
    cases h : r j <;> simp only [sumTerms,List.foldr_cons,jetOps,entries,List.filterMap_cons,h,fixedPart,residualJet,rowJet] at *
    · rw [add_assoc_jet]
      rw [ih]
    all_goals
      rw [zero_mul_jet,add_zero_left,add_swap_jet,ih]

/-- Project the dense reference sum of constant coefficients to the three
ordinary matrix-vector products. -/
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
    ext <;> simp [constant,jetMul,jetAdd]

private theorem list_dot (a b : Fin n → K) :
    ((List.finRange n).map fun j => a j*b j).sum = dotProduct a b := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  rfl

/-- Lift a prepared fixed kernel to jets with just three structured actions;
no factor recognition, coefficient derivatives, or dense matrices at run time. -/
def fixedJet (p : FixedCompiler.Kernel K m n) (v : Vector (Jet K) n) : Vector (Jet K) m :=
  let a := FixedCompiler.run p (vmap Jet.value v)
  let b := FixedCompiler.run p (vmap Jet.first v)
  let c := FixedCompiler.run p (vmap Jet.second v)
  Vector.ofFn fun i => ⟨a.get i,b.get i,c.get i⟩

theorem fixed_jet_sound (A : Matrix (Fin m) (Fin n) K) (p : FixedCompiler.Certified A)
    (v : Vector (Jet K) n) (i : Fin m) :
    (fixedJet p.kernel v).get i = sumTerms jetOps (fun j => constant (A i j)) v.get (List.finRange n) := by
  rw [constant_sum]
  simp only [fixedJet,get_ofFn']
  rw [p.primal _,p.primal _,p.primal _]
  ext <;> simp only [Matrix.mulVec, list_dot] <;> congr 1 <;> funext j <;> simp

structure Plan (K : Type) (m n : Nat) where
  fixedKernel : FixedCompiler.Kernel K m n
  activeRows : Vector (List (Fin n × Residual K)) m
  activeCols : Vector (List (Fin m × Residual K)) n

/-- Always return a certified fixed plan; dense fallback is total even if
selection is changed in future. Selection is run only during preparation. -/
def chooseFixed [DecidableEq K] (budget ww sw : Nat) (A : Matrix (Fin m) (Fin n) K) : FixedCompiler.Certified A :=
  match FixedCompiler.select budget ww sw A with
  | some p => p.plan
  | none => FixedCompiler.dense A

def prepare [DecidableEq K] (budget ww sw : Nat) (p : Staging.Staged K m n) : Plan K m n :=
  let fixed : Matrix (Fin m) (Fin n) K := fun i j => fixedPart ((p.get i).get j)
  ⟨(chooseFixed budget ww sw fixed).kernel,
   Vector.ofFn fun i => entries (p.get i).get (List.finRange n),
   Vector.ofFn fun j => entries (fun i => (p.get i).get j) (List.finRange m)⟩

def compile [DecidableEq K] (budget ww sw : Nat) (d : Nat → K)
    (a : Fin m → Fin n → Coeff K) : Plan K m n :=
  prepare budget ww sw (Staging.stageMatrix d a)

def run (p : Plan K m n) (x : Nat → K) (v : Vector K n) : Vector K m :=
  let a := FixedCompiler.run p.fixedKernel v
  Vector.ofFn fun i => a.get i + rowValue (p.activeRows.get i) x v

def runJet (p : Plan K m n) (x : Nat → Jet K) (v : Vector (Jet K) n) : Vector (Jet K) m :=
  let a := fixedJet p.fixedKernel v
  Vector.ofFn fun i => jetAdd (a.get i) (rowJet (p.activeRows.get i) x v)

/-- Transpose action at the current active environment. This is the input
cotangent, not the derivative with respect to the active coefficients. -/
def reverse (p : Plan K m n) (x : Nat → K) (w : Vector K m) : Vector K n :=
  let a := FixedCompiler.reverse p.fixedKernel w
  Vector.ofFn fun j => a.get j + rowValue (p.activeCols.get j) x w

/-- Dense unoptimized source semantics, independent of fixed recognition. -/
def referenceJet (d : Nat → K) (a : Fin m → Fin n → Coeff K)
    (x : Nat → Jet K) (v : Vector (Jet K) n) : Vector (Jet K) m :=
  Vector.ofFn fun i => sumTerms jetOps (fun j => sourceJet d x (a i j)) v.get (List.finRange n)

theorem prepare_jet_sound [DecidableEq K] (budget ww sw : Nat) (p : Staging.Staged K m n)
    (x : Nat → Jet K) (v : Vector (Jet K) n) (i : Fin m) :
    (runJet (prepare budget ww sw p) x v).get i =
      sumTerms jetOps (fun j => residualJet x ((p.get i).get j)) v.get (List.finRange n) := by
  let a : Matrix (Fin m) (Fin n) K := fun i j => fixedPart ((p.get i).get j)
  simp only [runJet,prepare,get_ofFn']
  exact (congrArg (fun z => jetAdd z (rowJet (entries (p.get i).get (List.finRange n)) x v))
    (fixed_jet_sound a (chooseFixed budget ww sw a) v i)).trans (row_split _ _ x v)

theorem compile_jet_sound [DecidableEq K] (budget ww sw : Nat) (d : Nat → K)
    (a : Fin m → Fin n → Coeff K) (x : Nat → Jet K) (v : Vector (Jet K) n) :
    runJet (compile budget ww sw d a) x v = referenceJet d a x v := by
  apply Vector.ext; intro i hi
  change (runJet (compile budget ww sw d a) x v).get ⟨i,hi⟩ = (referenceJet d a x v).get ⟨i,hi⟩
  rw [compile,prepare_jet_sound]
  simp only [referenceJet,get_ofFn',Staging.stageMatrix,stage_jet]

theorem jet_primal (p : Plan K m n) (x : Nat → Jet K) (v : Vector (Jet K) n) :
    vmap Jet.value (runJet p x v) = run p (fun i => (x i).value) (vmap Jet.value v) := by
  apply Vector.ext; intro i hi
  change (vmap Jet.value (runJet p x v)).get ⟨i,hi⟩ = (run p (fun i => (x i).value) (vmap Jet.value v)).get ⟨i,hi⟩
  simp only [runJet,run,OperatorJet.vmap_get,get_ofFn',jetAdd,fixedJet,row_value]

private theorem sum_value (a b : Fin n → Jet K) (js : List (Fin n)) :
    (sumTerms jetOps a b js).value = (js.map (fun j => (a j).value*(b j).value)).sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change (a j).value*(b j).value + (sumTerms jetOps a b js).value = _
    rw [ih,List.map_cons,List.sum_cons]

private theorem value_constant (v : Vector K n) : vmap Jet.value (vmap constant v) = v := by
  apply Vector.ext; intro i hi
  change (vmap Jet.value (vmap constant v)).get ⟨i,hi⟩ = v.get ⟨i,hi⟩
  simp only [OperatorJet.vmap_get,constant]

private theorem row_scalar_split (r : Fin n → Residual K) (x : Nat → K) (v : Vector K n) :
    dotProduct (fun j => fixedPart (r j)) v.get + rowValue (entries r (List.finRange n)) x v =
      dotProduct (fun j => residualEval x (r j)) v.get := by
  have h := congrArg Jet.value (row_split r (List.finRange n) (fun i => constant (x i)) (vmap constant v))
  simpa only [jetAdd, sum_value, row_value, constant, OperatorJet.vmap_get, value_constant,
    residual_primal, list_dot] using h

theorem prepare_primal_sound [DecidableEq K] (budget ww sw : Nat) (p : Staging.Staged K m n)
    (x : Nat → K) (v : Vector K n) :
    (run (prepare budget ww sw p) x v).get = (Staging.matrix p x).mulVec v.get := by
  let a : Matrix (Fin m) (Fin n) K := fun i j => fixedPart ((p.get i).get j)
  funext i
  simp only [run,prepare,get_ofFn']
  exact (congrArg (fun z => z + rowValue (entries (p.get i).get (List.finRange n)) x v)
    (congrFun ((chooseFixed budget ww sw a).primal v) i)).trans
      (row_scalar_split (p.get i).get x v)

theorem prepare_reverse_sound [DecidableEq K] (budget ww sw : Nat) (p : Staging.Staged K m n)
    (x : Nat → K) (w : Vector K m) :
    (reverse (prepare budget ww sw p) x w).get = (Staging.matrix p x).transpose.mulVec w.get := by
  let a : Matrix (Fin m) (Fin n) K := fun i j => fixedPart ((p.get i).get j)
  funext j
  simp only [reverse,prepare,get_ofFn']
  exact (congrArg (fun z => z + rowValue (entries (fun i => (p.get i).get j) (List.finRange m)) x w)
    (congrFun ((chooseFixed budget ww sw a).adjoint w) j)).trans
      (row_scalar_split (fun i => (p.get i).get j) x w)

def reference (d : Nat → K) (a : Fin m → Fin n → Coeff K) (x : Nat → K) (v : Vector K n) : Vector K m :=
  let mat : Matrix (Fin m) (Fin n) K := fun i j => Staging.eval d x (a i j)
  Vector.ofFn (mat.mulVec v.get)

theorem compile_primal_sound [DecidableEq K] (budget ww sw : Nat) (d : Nat → K)
    (a : Fin m → Fin n → Coeff K) (x : Nat → K) (v : Vector K n) :
    run (compile budget ww sw d a) x v = reference d a x v := by
  apply Vector.ext; intro i hi
  change (run (compile budget ww sw d a) x v).get ⟨i,hi⟩ = (reference d a x v).get ⟨i,hi⟩
  rw [compile,prepare_primal_sound,Staging.stage_matrix_sound]
  simp only [reference,get_ofFn']

theorem compile_reverse_sound [DecidableEq K] (budget ww sw : Nat) (d : Nat → K)
    (a : Fin m → Fin n → Coeff K) (x : Nat → K) (w : Vector K m) :
    (reverse (compile budget ww sw d a) x w).get =
      (Matrix.of (fun i j => Staging.eval d x (a i j))).transpose.mulVec w.get := by
  rw [compile,prepare_reverse_sound,Staging.stage_matrix_sound]
  rfl

theorem reference_jet_primal [DecidableEq K] (budget ww sw : Nat) (d : Nat → K)
    (a : Fin m → Fin n → Coeff K) (x : Nat → Jet K) (v : Vector (Jet K) n) :
    vmap Jet.value (referenceJet d a x v) = reference d a (fun i => (x i).value) (vmap Jet.value v) := by
  rw [← compile_jet_sound budget ww sw,jet_primal,compile_primal_sound]

#eval do
  -- A fixed diagonal plus two active off-diagonal entries. Change active
  -- values AFTER preparation and compare all components with the dense source.
  let a : Fin 3 → Fin 3 → Coeff ℚ := fun i j =>
    if i = j then .data i.val else if i.val == 0 then .mul (.active j.val) (.active j.val) else .lit 0
  let d : Nat → ℚ := fun i => i+1
  let p := compile 2 1 1 d a
  unless p.activeRows.toList.map List.length == [2,0,0] do throw (IO.userError "active support")
  let v : Vector (Jet ℚ) 3 := Vector.ofFn fun i => ⟨i.val+1,2,0⟩
  for k in [0,1,3,7] do
    let x : Nat → Jet ℚ := fun i => ⟨k+i,1,2⟩
    let y := runJet p x v
    let z := referenceJet d a x v
    unless (List.finRange 3).all (fun i => (y.get i).value == (z.get i).value &&
      (y.get i).first == (z.get i).first && (y.get i).second == (z.get i).second) do
      throw (IO.userError "mixed jet mismatch")
    let w : Vector ℚ 3 := Vector.ofFn fun i => i.val+2
    let mat : Matrix (Fin 3) (Fin 3) ℚ := fun i j => Staging.eval d (fun i => (x i).value) (a i j)
    unless (List.finRange 3).all (fun j => (reverse p (fun i => (x i).value) w).get j == mat.transpose.mulVec w.get j) do
      throw (IO.userError "mixed reverse mismatch")
  IO.println "PASS mixed fixed/active kernel fixtures"

end AxiomADResearch.MixedOperator
