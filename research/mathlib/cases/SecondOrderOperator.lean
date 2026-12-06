import TypedOperatorPlan
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace AxiomADResearch.OperatorJet

open AxiomADResearch.TypedOperator (Plan)

/-- Actual second directional derivative, not the Taylor coefficient / 2. -/
structure Jet (K : Type) where
  value : K
  first : K
  second : K
  deriving Repr

structure Ops (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K

variable {K : Type} [Field K]

def jetAdd (a b : Jet K) : Jet K := ⟨a.value+b.value,a.first+b.first,a.second+b.second⟩
def jetMul (a b : Jet K) : Jet K :=
  ⟨a.value*b.value,a.first*b.value+a.value*b.first,
   a.second*b.value+2*a.first*b.first+a.value*b.second⟩

def jetOps : Ops (Jet K) := ⟨⟨0,0,0⟩,⟨1,0,0⟩,jetAdd,jetMul⟩
def scalarOps : Ops K := ⟨0,1,(·+·),(·*·)⟩

def vmap {α β : Type} {n : Nat} (f : α → β) (v : Vector α n) : Vector β n :=
  Vector.ofFn fun i => f (v.get i)

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

@[simp] theorem vmap_get {α β : Type} {n : Nat} (f : α → β) (v : Vector α n) (i : Fin n) :
    (vmap f v).get i = f (v.get i) := get_ofFn' _ i

def mapPlan {α β : Type} (f : α → β) : {m n : Nat} → Plan α m n → Plan β m n
  | _,_,.zero m n => .zero m n
  | _,_,.identity n => .identity n
  | _,_,.dense a => .dense (vmap (vmap f) a)
  | _,_,.diagonal d => .diagonal (vmap f d)
  | _,_,.outer u v => .outer (vmap f u) (vmap f v)
  | _,_,.scale a p => .scale (f a) (mapPlan f p)
  | _,_,.add p q => .add (mapPlan f p) (mapPlan f q)
  | _,_,.chain p q => .chain (mapPlan f p) (mapPlan f q)

def sumTerms {α : Type} (o : Ops α) (a b : Fin n → α) (js : List (Fin n)) : α :=
  js.foldr (fun j s => o.add (o.mul (a j) (b j)) s) o.zero

def dot {α : Type} (o : Ops α) (a b : Vector α n) : α := sumTerms o a.get b.get (List.finRange n)

/-- Execute all operators on scalar jets, using materialized vector intermediates
and structured outer/diagonal/chain actions. No dense Hessian is built. -/
def run {α : Type} (o : Ops α) : {m n : Nat} → Plan α m n → Vector α n → Vector α m
  | _,_,.zero _ _,_ => Vector.ofFn fun _ => o.zero
  | _,_,.identity _,x => x
  | _,_,.dense a,x => Vector.ofFn fun i => dot o (a.get i) x
  | _,_,.diagonal d,x => Vector.ofFn fun i => o.mul (d.get i) (x.get i)
  | _,_,.outer u v,x => let q := dot o v x; Vector.ofFn fun i => o.mul (u.get i) q
  | _,_,.scale a p,x => let y := run o p x; Vector.ofFn fun i => o.mul a (y.get i)
  | _,_,.add p q,x =>
    let y := run o p x; let z := run o q x
    Vector.ofFn fun i => o.add (y.get i) (z.get i)
  | _,_,.chain p q,x => run o p (run o q x)

structure Hom {α β : Type} (o : Ops α) (p : Ops β) (f : α → β) : Prop where
  zero : f o.zero = p.zero
  one : f o.one = p.one
  add : ∀ a b, f (o.add a b) = p.add (f a) (f b)
  mul : ∀ a b, f (o.mul a b) = p.mul (f a) (f b)

private theorem sum_map {α β : Type} (o : Ops α) (p : Ops β) (f : α → β) (h : Hom o p f)
    (a b : Fin n → α) (js : List (Fin n)) :
    f (sumTerms o a b js) = sumTerms p (fun j => f (a j)) (fun j => f (b j)) js := by
  induction js with
  | nil => exact h.zero
  | cons j rest ih => simp only [sumTerms,List.foldr_cons] at ih ⊢; rw [h.add,h.mul,ih]

private theorem dot_map {α β : Type} (o : Ops α) (p : Ops β) (f : α → β) (h : Hom o p f)
    (a b : Vector α n) : f (dot o a b) = dot p (vmap f a) (vmap f b) := by
  unfold dot
  rw [sum_map o p f h]
  congr 1 <;> funext j <;> simp

/-- Natural transformation for the actual interpreter. Evaluating a curve
at a point commutes with every operator constructor and every vector action. -/
theorem run_map {α β : Type} (o : Ops α) (p : Ops β) (f : α → β) (h : Hom o p f)
    (q : Plan α m n) (x : Vector α n) : vmap f (run o q x) = run p (mapPlan f q) (vmap f x) := by
  induction q with
  | zero a b =>
    apply Vector.ext; intro i hi
    change (vmap f (run o (.zero a b) x)).get ⟨i,hi⟩ = _
    simp [run,mapPlan,vmap_get,get_ofFn',h.zero]
  | identity n => rfl
  | dense a =>
    apply Vector.ext; intro i hi
    change (vmap f (run o (.dense a) x)).get ⟨i,hi⟩ = (run p (mapPlan f (.dense a)) (vmap f x)).get ⟨i,hi⟩
    simp only [run,mapPlan,vmap_get,get_ofFn']
    exact dot_map o p f h _ _
  | diagonal d =>
    apply Vector.ext; intro i hi
    change (vmap f (run o (.diagonal d) x)).get ⟨i,hi⟩ = (run p (mapPlan f (.diagonal d)) (vmap f x)).get ⟨i,hi⟩
    simp [run,mapPlan,vmap_get,get_ofFn',h.mul]
  | outer u v =>
    apply Vector.ext; intro i hi
    change (vmap f (run o (.outer u v) x)).get ⟨i,hi⟩ = (run p (mapPlan f (.outer u v)) (vmap f x)).get ⟨i,hi⟩
    simp only [run,mapPlan,vmap_get,get_ofFn',h.mul,dot_map o p f h]
  | scale a q ih =>
    apply Vector.ext; intro i hi
    change (vmap f (run o (.scale a q) x)).get ⟨i,hi⟩ = (run p (mapPlan f (.scale a q)) (vmap f x)).get ⟨i,hi⟩
    simp only [run,mapPlan,vmap_get,get_ofFn',h.mul,← ih x]
  | add q r hq hr =>
    apply Vector.ext; intro i hi
    change (vmap f (run o (.add q r) x)).get ⟨i,hi⟩ = (run p (mapPlan f (.add q r)) (vmap f x)).get ⟨i,hi⟩
    simp only [run,mapPlan,vmap_get,get_ofFn',h.add,← hq x,← hr x]
  | chain q r hq hr => simp only [run,mapPlan,hq,hr]

private theorem sum_scalar (a b : Fin n → K) (js : List (Fin n)) :
    sumTerms scalarOps a b js = (js.map (fun j => a j*b j)).sum := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [sumTerms,List.foldr_cons,scalarOps,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]

private theorem dot_scalar (a b : Vector K n) : dot scalarOps a b = dotProduct a.get b.get := by
  rw [dot,sum_scalar,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  rfl

/-- Ordinary scalar execution is the previous round's typed interpreter. -/
theorem scalar_run (p : Plan K m n) (x : Vector K n) : run scalarOps p x = TypedOperator.run p x := by
  induction p with
  | zero a b => rfl
  | identity n => rfl
  | dense a => simp only [run,TypedOperator.run,dot_scalar]
  | diagonal d => rfl
  | outer u v => simp only [run,TypedOperator.run,dot_scalar]; rfl
  | scale a p ih => simp only [run,TypedOperator.run,ih]; rfl
  | add p q hp hq => simp only [run,TypedOperator.run,hp,hq]; rfl
  | chain p q hp hq => simp only [run,TypedOperator.run,hp,hq]

/-- Projection of a jet result gives the existing interpreter's primal action. -/
theorem primal_sound (p : Plan (Jet K) m n) (x : Vector (Jet K) n) :
    vmap Jet.value (run jetOps p x) = TypedOperator.run (mapPlan Jet.value p) (vmap Jet.value x) := by
  rw [run_map jetOps scalarOps Jet.value ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩,scalar_run]

abbrev Curve := Real → Jet Real

noncomputable def curveOps : Ops Curve :=
  ⟨fun _ => jetOps.zero,fun _ => jetOps.one,
   fun a b t => jetAdd (a t) (b t),fun a b t => jetMul (a t) (b t)⟩

def Valid (c : Curve) : Prop := ∀ t,
  HasDerivAt (fun s => (c s).value) (c t).first t ∧
  HasDerivAt (fun s => (c s).first) (c t).second t

private theorem zero_valid : Valid curveOps.zero := by
  intro t; exact ⟨hasDerivAt_const t _,hasDerivAt_const t _⟩

private theorem add_valid (a b : Curve) (ha : Valid a) (hb : Valid b) : Valid (curveOps.add a b) := by
  intro t
  exact ⟨(ha t).1.fun_add (hb t).1,(ha t).2.fun_add (hb t).2⟩

private theorem mul_valid (a b : Curve) (ha : Valid a) (hb : Valid b) : Valid (curveOps.mul a b) := by
  intro t
  constructor
  · exact (ha t).1.fun_mul (hb t).1
  · have h := ((ha t).2.fun_mul (hb t).1).fun_add ((ha t).1.fun_mul (hb t).2)
    convert h using 1
    · rfl
    · simp only [curveOps,jetMul]; ring

private theorem sum_valid (a b : Fin n → Curve) (js : List (Fin n))
    (ha : ∀ j, Valid (a j)) (hb : ∀ j, Valid (b j)) : Valid (sumTerms curveOps a b js) := by
  induction js with
  | nil => exact zero_valid
  | cons j rest ih => exact add_valid _ _ (mul_valid _ _ (ha j) (hb j)) ih

private theorem dot_valid (a b : Vector Curve n) (ha : ∀ j, Valid (a.get j)) (hb : ∀ j, Valid (b.get j)) :
    Valid (dot curveOps a b) := sum_valid _ _ _ ha hb

def ValidPlan : {m n : Nat} → Plan Curve m n → Prop
  | _,_,.zero _ _ => True
  | _,_,.identity _ => True
  | _,_,.dense a => ∀ i j, Valid ((a.get i).get j)
  | _,_,.diagonal d => ∀ j, Valid (d.get j)
  | _,_,.outer u v => (∀ i, Valid (u.get i)) ∧ (∀ j, Valid (v.get j))
  | _,_,.scale a p => Valid a ∧ ValidPlan p
  | _,_,.add p q => ValidPlan p ∧ ValidPlan q
  | _,_,.chain p q => ValidPlan p ∧ ValidPlan q

theorem run_valid (p : Plan Curve m n) (hp : ValidPlan p) (x : Vector Curve n)
    (hx : ∀ j, Valid (x.get j)) (i : Fin m) : Valid ((run curveOps p x).get i) := by
  induction p with
  | zero a b => simpa only [run,get_ofFn'] using zero_valid
  | identity n => exact hx i
  | dense a => simpa only [run,get_ofFn'] using dot_valid (a.get i) x (hp i) hx
  | diagonal d => simpa only [run,get_ofFn'] using mul_valid _ _ (hp i) (hx i)
  | outer u v => simpa only [run,get_ofFn'] using mul_valid _ _ (hp.1 i) (dot_valid v x hp.2 hx)
  | scale a p ih => simpa only [run,get_ofFn'] using mul_valid _ _ hp.1 (ih hp.2 x hx i)
  | add p q hq hr => simpa only [run,get_ofFn'] using add_valid _ _ (hq hp.1 x hx i) (hr hp.2 x hx i)
  | chain p q hq hr => exact hq hp.1 _ (fun j => hr hp.2 x hx j) i

/-- The executable point evaluator for arbitrary smooth coefficient and input
curves, requiring valid leaf derivatives as explicit contracts. -/
noncomputable def point (p : Plan Curve m n) (x : Vector Curve n) (t : Real) : Vector (Jet Real) m :=
  run jetOps (mapPlan (fun c => c t) p) (vmap (fun c => c t) x)

theorem point_sound (p : Plan Curve m n) (x : Vector Curve n) (t : Real) (i : Fin m) :
    (point p x t).get i = ((run curveOps p x).get i) t := by
  have h := run_map curveOps jetOps (fun c : Curve => c t) ⟨rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩ p x
  exact (congrArg (fun v => v.get i) h).symm.trans (vmap_get _ _ _)

/-- Classical first and second directional derivatives of the actual point
execution, for every shape-compatible plan of smooth coefficient curves. -/
theorem classical_second (p : Plan Curve m n) (hp : ValidPlan p) (x : Vector Curve n)
    (hx : ∀ j, Valid (x.get j)) (i : Fin m) (t : Real) :
    HasDerivAt (fun s => ((point p x s).get i).value) ((point p x t).get i).first t ∧
    HasDerivAt (deriv (fun s => ((point p x s).get i).value)) ((point p x t).get i).second t := by
  have hv := run_valid p hp x hx i
  have he : (fun s => (point p x s).get i) = (run curveOps p x).get i := by
    funext s; exact point_sound p x s i
  have h1 : ∀ s, HasDerivAt (fun u => ((point p x u).get i).value) ((point p x s).get i).first s := by
    intro s
    simpa only [show ∀ u, (point p x u).get i = ((run curveOps p x).get i) u from congrFun he] using (hv s).1
  refine ⟨h1 t,?_⟩
  have hd : deriv (fun s => ((point p x s).get i).value) = fun s => ((point p x s).get i).first := by
    funext s; exact (h1 s).deriv
  rw [hd]
  simpa only [show ∀ u, (point p x u).get i = ((run curveOps p x).get i) u from congrFun he] using (hv t).2

#eval do
  -- A(t) = (2+t) times diag(3+t²), input x(t) = 4+t.
  -- At t=0: value 24, first 18, second 22.
  let p : Plan (Jet ℚ) 2 2 := .scale ⟨2,1,0⟩ (.diagonal (Vector.ofFn fun _ => ⟨3,0,2⟩))
  let x : Vector (Jet ℚ) 2 := Vector.ofFn fun _ => ⟨4,1,0⟩
  let z := (run jetOps p x).get 0
  unless z.value == 24 && z.first == 18 && z.second == 22 do throw (IO.userError "active second derivative")
  let q : Plan (Jet ℚ) 2 2 := .outer (Vector.ofFn fun _ => ⟨2,1,0⟩) (Vector.ofFn fun _ => ⟨3,0,0⟩)
  let r := (run jetOps (.chain p q) x).get 1
  unless r.value == 288 && r.first == 360 && r.second == 480 do throw (IO.userError "composed active jets")
  IO.println "PASS second-order active operator fixtures"

end AxiomADResearch.OperatorJet
