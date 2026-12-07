import MixedOperatorKernel

namespace AxiomADResearch.MixedPullback

open MixedOperator (residualJet)
open OperatorJet (Jet jetAdd jetMul jetOps sumTerms vmap)
open Staging (Residual)
variable {K : Type} [Field K] {m n : Nat}

/-- Sparse parameter adjoints. Multiple occurrences of an index contribute
additively; they are not overwritten. The caller chooses a dense or sparse
accumulator appropriate to the parameter address space. -/
abbrev Gradient (K : Type) := List (Nat × K)

def pair (g : Gradient K) (direction : Nat → K) : K :=
  (g.map fun p => p.2 * direction p.1).sum

def atParam (g : Gradient K) (i : Nat) : K :=
  ((g.filter fun p => p.1 == i).map Prod.snd).sum

theorem pair_append (g h : Gradient K) (direction : Nat → K) :
    pair (g++h) direction = pair g direction + pair h direction := by
  simp [pair]

theorem pair_flatMap {α : Type} (l : List α) (f : α → Gradient K) (direction : Nat → K) :
    pair (l.flatMap f) direction = (l.map fun a => pair (f a) direction).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons,pair_append,ih,List.map_cons,List.sum_cons]

/-- The executable coordinate accumulator agrees with the sparse list's
pairing against a unit parameter direction. -/
theorem pair_coordinate (g : Gradient K) (i : Nat) :
    pair g (fun j => if j = i then 1 else 0) = atParam g i := by
  induction g with
  | nil => rfl
  | cons p g ih =>
    obtain ⟨j,a⟩ := p
    by_cases h : j = i
    · subst j
      simpa [pair,atParam] using congrArg (fun z => a+z) ih
    · simpa [pair,atParam,h] using ih

/-- A coefficient expression tape holds its evaluated child values. A
multiplication pullback does not re-evaluate either child's expression. -/
inductive Tape (K : Type) where
  | lit (v : K)
  | active (i : Nat) (v : K)
  | add (v : K) (a b : Tape K)
  | mul (v : K) (a b : Tape K)
  | neg (v : K) (a : Tape K)

def Tape.value : Tape K → K
  | .lit v | .active _ v | .add v _ _ | .mul v _ _ | .neg v _ => v

def tape (x : Nat → K) : Residual K → Tape K
  | .lit v => .lit v
  | .active i => .active i (x i)
  | .add a b => let u := tape x a; let v := tape x b; .add (u.value+v.value) u v
  | .mul a b => let u := tape x a; let v := tape x b; .mul (u.value*v.value) u v
  | .neg a => let u := tape x a; .neg (-u.value) u

def back : Tape K → K → Gradient K
  | .lit _, _ => []
  | .active i _, w => [(i,w)]
  | .add _ a b, w => back a w ++ back b w
  | .mul _ a b, w => back a (w*b.value) ++ back b (w*a.value)
  | .neg _ a, w => back a (-w)

theorem tape_value (x : Nat → K) (e : Residual K) :
    (tape x e).value = Staging.residualEval x e := by
  induction e <;> simp_all [tape,Tape.value,Staging.residualEval]

/-- Reverse/forward duality for the actual expression tape, with arbitrary
parameter directions and repeated parameter indices. -/
theorem tape_pair (x : Nat → Jet K) (e : Residual K) (w : K) :
    pair (back (tape (fun i => (x i).value) e) w) (fun i => (x i).first) = w * (residualJet x e).first := by
  induction e generalizing w with
  | lit v => simp [tape,back,pair,residualJet,MixedOperator.constant]
  | active i => simp [tape,back,pair,residualJet]
  | add a b ha hb => simp only [tape,back,pair_append,ha,hb,residualJet,jetAdd]; ring
  | mul a b ha hb =>
    simp only [tape,back,pair_append,ha,hb,tape_value,← MixedOperator.residual_primal,residualJet,jetMul]
    ring
  | neg a ha => simp only [tape,back,ha,residualJet,MixedOperator.jetNeg]; ring

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

private theorem list_dot (a b : Fin n → K) :
    ((List.finRange n).map fun j => a j*b j).sum = dotProduct a b := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  rfl

/-- Coefficient pullback only visits the retained active entries; fixed
matrix factors do not get parameter adjoints. -/
def parameters (p : MixedOperator.Plan K m n) (x : Nat → K) (v : Vector K n) (w : Vector K m) : Gradient K :=
  (List.finRange m).flatMap fun i => (p.activeRows.get i).flatMap fun a =>
    back (tape x a.2) (w.get i * v.get a.1)

private theorem row_parameter_pair (r : Fin n → Residual K) (js : List (Fin n))
    (x : Nat → Jet K) (v : Vector (Jet K) n) (w : K) :
    pair ((MixedOperator.entries r js).flatMap fun a =>
      back (tape (fun i => (x i).value) a.2) (w*(v.get a.1).value)) (fun i => (x i).first) =
      w * (js.map fun j => (residualJet x (r j)).first * (v.get j).value).sum := by
  induction js with
  | nil => simp [MixedOperator.entries,pair]
  | cons j js ih =>
    cases h : r j <;> simp only [MixedOperator.entries,List.filterMap_cons,h,List.flatMap_cons,List.map_cons,List.sum_cons,residualJet,MixedOperator.constant] at *
    · simpa only [zero_mul,zero_add] using ih
    all_goals
      rw [pair_append,tape_pair,ih]
      simp only [residualJet]
      ring

private def derivativeMatrix (p : Staging.Staged K m n) (x : Nat → Jet K) : Matrix (Fin m) (Fin n) K :=
  fun i j => (residualJet x ((p.get i).get j)).first

theorem parameter_pair [DecidableEq K] (budget ww sw : Nat) (p : Staging.Staged K m n)
    (x : Nat → Jet K) (v : Vector (Jet K) n) (w : Vector K m) :
    pair (parameters (MixedOperator.prepare budget ww sw p) (fun i => (x i).value) (vmap Jet.value v) w)
      (fun i => (x i).first) = dotProduct w.get ((derivativeMatrix p x).mulVec (vmap Jet.value v).get) := by
  simp only [parameters,MixedOperator.prepare,get_ofFn']
  rw [pair_flatMap,← list_dot]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [OperatorJet.vmap_get]
  rw [row_parameter_pair]
  congr 1
  unfold Matrix.mulVec derivativeMatrix
  rw [← list_dot]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [OperatorJet.vmap_get]

private theorem sum_first (a b : Fin n → Jet K) (js : List (Fin n)) :
    (sumTerms jetOps a b js).first =
      (js.map fun j => (a j).value*(b j).first).sum + (js.map fun j => (a j).first*(b j).value).sum := by
  induction js with
  | nil => simp [sumTerms,jetOps]
  | cons j js ih =>
    change (a j).first*(b j).value + (a j).value*(b j).first + (sumTerms jetOps a b js).first = _
    rw [ih]
    simp only [List.map_cons,List.sum_cons]
    ring

theorem prepared_first [DecidableEq K] (budget ww sw : Nat) (p : Staging.Staged K m n)
    (x : Nat → Jet K) (v : Vector (Jet K) n) :
    (vmap Jet.first (MixedOperator.runJet (MixedOperator.prepare budget ww sw p) x v)).get =
      (Staging.matrix p (fun i => (x i).value)).mulVec (vmap Jet.first v).get +
      (derivativeMatrix p x).mulVec (vmap Jet.value v).get := by
  funext i
  simp only [OperatorJet.vmap_get,MixedOperator.prepare_jet_sound,sum_first,Pi.add_apply,Matrix.mulVec]
  rw [← list_dot,← list_dot]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro j _
    simp only [Staging.matrix,MixedOperator.residual_primal,OperatorJet.vmap_get]
  · congr 1
    apply List.map_congr_left
    intro j _
    simp only [derivativeMatrix,OperatorJet.vmap_get]

/-- Whole mixed-kernel VJP contract: differentiate both the input vector and
all active matrix coefficients, including overlapping active indices. -/
theorem prepared_pair [DecidableEq K] (budget ww sw : Nat) (p : Staging.Staged K m n)
    (x : Nat → Jet K) (v : Vector (Jet K) n) (w : Vector K m) :
    let c := MixedOperator.prepare budget ww sw p
    dotProduct w.get (vmap Jet.first (MixedOperator.runJet c x v)).get =
      dotProduct (MixedOperator.reverse c (fun i => (x i).value) w).get (vmap Jet.first v).get +
      pair (parameters c (fun i => (x i).value) (vmap Jet.value v) w) (fun i => (x i).first) := by
  dsimp only
  rw [prepared_first,dotProduct_add,MixedOperator.prepare_reverse_sound,parameter_pair]
  congr 1
  exact (Matrix.dotProduct_transpose_mulVec (Staging.matrix p (fun i => (x i).value))
    (vmap Jet.first v).get w.get).symm.trans
      (dotProduct_comm (vmap Jet.first v).get ((Staging.matrix p (fun i => (x i).value)).transpose.mulVec w.get))

theorem compiled_pair [DecidableEq K] (budget ww sw : Nat) (d : Nat → K)
    (a : Fin m → Fin n → Staging.Coeff K) (x : Nat → Jet K) (v : Vector (Jet K) n) (w : Vector K m) :
    let c := MixedOperator.compile budget ww sw d a
    dotProduct w.get (vmap Jet.first (MixedOperator.runJet c x v)).get =
      dotProduct (MixedOperator.reverse c (fun i => (x i).value) w).get (vmap Jet.first v).get +
      pair (parameters c (fun i => (x i).value) (vmap Jet.value v) w) (fun i => (x i).first) :=
  prepared_pair budget ww sw (Staging.stageMatrix d a) x v w

#eval do
  let r : Residual ℚ := .mul (.active 0) (.add (.active 0) (.active 1))
  let t := tape (fun i => if i == 0 then 3 else 4) r
  let g := back t 1
  unless t.value == 21 && atParam g 0 == 10 && atParam g 1 == 3 do
    throw (IO.userError "repeated parameter derivative")
  let a : Fin 2 → Fin 2 → Staging.Coeff ℚ := fun i j => if i = j then .data i.val else .mul (.active 0) (.active 0)
  let p := MixedOperator.compile 1 1 1 (fun _ => 2) a
  let v : Vector ℚ 2 := Vector.ofFn fun i => i.val+1
  let w : Vector ℚ 2 := Vector.ofFn fun _ => 1
  let g := parameters p (fun _ => 3) v w
  unless atParam g 0 == 18 && atParam g 1 == 0 do throw (IO.userError "mixed coefficient pullback")
  IO.println "PASS mixed coefficient reverse-mode fixtures"

end AxiomADResearch.MixedPullback
