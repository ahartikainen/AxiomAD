import NativeLocalReal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.IntervalCases

/-! Independent exact-real SSA specification using the already refined local
Rust formulas. This is a mathematical reference, not the V4 planner or
executor, and no claim is made about the provenance of the descriptors. -/
namespace AxiomADResearch.NativeScalarGraphReal
open NativeLocalReal NativeTraceBudget NativeScalarLocal native_guards
open scoped BigOperators Filter Topology

/-- The actual ordered directional local kernel, specialized to exact
real primitives and the correct arity, agrees with the classical gradient
and Hessian contractions used by the tape proof. -/
theorem direction_real (op : Nat) (a b c da db dc : ℝ) (hop : op ≤ 8) :
    let l := localReal op a b c
    let width := if op = 8 then 3 else if op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 then 2 else 1
    directionSpec realOps l (da,db,dc) 0 width =
      some (contractGradient l.gradient da db dc,contractHessian l.hessian da db dc) := by
  interval_cases op <;> simp [directionSpec,localReal,localSpec,realOps,contractGradient,contractHessian,dot2,dot3]

abbrev Env (n : Nat) := Fin n → ℝ

structure Row (n : Nat) where
  op : Fin 9
  a : Fin n
  b : Fin n
  c : Fin n

inductive Tape : Nat → Nat → Type where
  | done : Tape n n
  | step : Row n → Tape (n+1) m → Tape n m

noncomputable def value (r : Row n) (x : Env n) : ℝ :=
  realOp r.op.val (x r.a) (x r.b) (x r.c)

noncomputable def localJet (r : Row n) (x : Env n) : ScalarLocal ℝ :=
  localReal r.op.val (x r.a) (x r.b) (x r.c)

noncomputable def tangent (r : Row n) (x d : Env n) : ℝ :=
  contractGradient (localJet r x).gradient (d r.a) (d r.b) (d r.c)

noncomputable def eval : Tape n m → Env n → Env m
  | .done, x => x
  | .step r rest, x => eval rest (Fin.snoc x (value r x))

noncomputable def forward : Tape n m → Env n → Env n → Env m
  | .done, _, d => d
  | .step r rest, x, d =>
    forward rest (Fin.snoc x (value r x)) (Fin.snoc d (tangent r x d))

noncomputable def domains : Tape n m → Env n → Prop
  | .done, _ => True
  | .step r rest, x => realDomain r.op.val (x r.a) (x r.b) ∧
      domains rest (Fin.snoc x (value r x))

/-- The complete exact forward sweep over any normalized scalar tape is a
classical derivative along arbitrary differentiable input curves. -/
theorem forward_derivative (t : Tape n m) (x : ℝ → Env n) (d : Env n) (s : ℝ)
    (hx : ∀ i, HasDerivAt (fun u => x u i) (d i) s)
    (hd : domains t (x s)) (i : Fin m) :
    HasDerivAt (fun u => eval t (x u) i) (forward t (x s) d i) s := by
  induction t with
  | done => exact hx i
  | step r rest ih =>
    unfold domains at hd
    simp only [eval,forward]
    apply ih
    · intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simpa [value,tangent,localJet,gradientReal] using
          localReal_first r.op.val (fun u => x u r.a) (fun u => x u r.b) (fun u => x u r.c)
            (d r.a) (d r.b) (d r.c) s (hx r.a) (hx r.b) (hx r.c) hd.1 (by omega)
      · simpa using hx k
    · exact hd.2

noncomputable def pair (w d : Env n) : ℝ := ∑ i, w i * d i

noncomputable def addAt (w : Env n) (i : Fin n) (a : ℝ) : Env n :=
  fun j => w j + if j = i then a else 0

theorem pair_addAt (w d : Env n) (i : Fin n) (a : ℝ) :
    pair (addAt w i a) d = pair w d + a*d i := by
  classical
  simp [pair, addAt, add_mul, Finset.sum_add_distrib, ite_mul]

noncomputable def pull (r : Row n) (x : Env n) (a : ℝ) (w : Env n) : Env n :=
  let g := (localJet r x).gradient
  addAt (addAt (addAt w r.a (a*g.1)) r.b (a*g.2.1)) r.c (a*g.2.2)

theorem pull_pair (r : Row n) (x d : Env n) (a : ℝ) (w : Env n) :
    pair (pull r x a w) d = pair w d + a*tangent r x d := by
  simp only [pull,pair_addAt,tangent,contractGradient]
  ring

noncomputable def tail (w : Env (n+1)) : Env n := fun i => w i.castSucc

theorem pair_snoc (w : Env (n+1)) (d : Env n) (v : ℝ) :
    pair w (Fin.snoc d v) = pair (tail w) d + w (Fin.last n)*v := by
  simp [pair,Fin.sum_univ_castSucc,tail]

noncomputable def reverse : Tape n m → Env n → Env m → Env n
  | .done, _, w => w
  | .step r rest, x, w =>
    let g := reverse rest (Fin.snoc x (value r x)) w
    pull r x (g (Fin.last _)) (tail g)

/-- Exact reverse sweep transposes the forward sweep, including repeated
operands (addAt always accumulates). -/
theorem reverse_pair (t : Tape n m) (x d : Env n) (w : Env m) :
    pair (reverse t x w) d = pair w (forward t x d) := by
  induction t with
  | done => rfl
  | step r rest ih =>
    simp only [reverse,forward,pull_pair,← pair_snoc]
    exact ih _ _ _

noncomputable def unit (i : Fin n) : Env n := fun j => if j = i then 1 else 0

theorem pair_unit_left (i : Fin n) (d : Env n) : pair (unit i) d = d i := by
  classical
  simp [pair,unit,ite_mul]

theorem pair_unit_right (i : Fin n) (w : Env n) : pair w (unit i) = w i := by
  classical
  simp [pair,unit,mul_ite]

noncomputable def gradient (t : Tape n m) (x : Env n) (output : Fin m) : Env n :=
  reverse t x (unit output)

/-- Each exact reverse output coordinate is the classical coordinate
partial of the chosen graph output. -/
theorem gradient_coordinate (t : Tape n m) (x : Env n) (output : Fin m)
    (hd : domains t x) (j : Fin n) :
    HasDerivAt (fun s : ℝ => eval t (fun k => x k+s*unit j k) output)
      (gradient t x output j) 0 := by
  have h := forward_derivative t (fun s k => x k+s*unit j k) (unit j) 0
    (fun k => by simpa using ((hasDerivAt_id 0).mul_const (unit j k)).const_add (x k)) (by simpa using hd) output
  have hp := reverse_pair t x (unit j) (unit output)
  rw [pair_unit_right,pair_unit_left] at hp
  simpa [gradient,← hp] using h

noncomputable def localHvp (r : Row n) (x d : Env n) : ℝ × ℝ × ℝ :=
  contractHessian (localJet r x).hessian (d r.a) (d r.b) (d r.c)

/-- The directional derivative of one accumulated pullback. This is the
product rule for each of the three contributions; aliasing retains all
three terms rather than overwriting any of them. -/
noncomputable def pullTangent (r : Row n) (x d : Env n) (a da : ℝ) (dw : Env n) : Env n :=
  let g := (localJet r x).gradient
  let h := localHvp r x d
  addAt (addAt (addAt dw r.a (da*g.1+a*h.1)) r.b (da*g.2.1+a*h.2.1)) r.c (da*g.2.2+a*h.2.2)

private theorem gate_derivative (p : Prop) [Decidable p] (f : ℝ → ℝ) (d s : ℝ)
    (hf : HasDerivAt f d s) :
    HasDerivAt (fun u => if p then f u else 0) (if p then d else 0) s := by
  by_cases h : p
  · simpa [h] using hf
  · simpa [h] using hasDerivAt_const s (0:ℝ)

theorem pull_derivative (r : Row n) (x : ℝ → Env n) (d : Env n) (a : ℝ → ℝ) (da : ℝ)
    (w : ℝ → Env n) (dw : Env n) (s : ℝ) (hx : ∀ i, HasDerivAt (fun u => x u i) (d i) s)
    (ha : HasDerivAt a da s) (hw : ∀ i, HasDerivAt (fun u => w u i) (dw i) s)
    (hd : realDomain r.op.val (x s r.a) (x s r.b)) (j : Fin n) :
    HasDerivAt (fun u => pull r (x u) (a u) (w u) j) (pullTangent r (x s) d (a s) da dw j) s := by
  obtain ⟨hg0,hg1,hg2⟩ := localReal_second r.op.val (fun u => x u r.a) (fun u => x u r.b)
    (fun u => x u r.c) (d r.a) (d r.b) (d r.c) s (hx r.a) (hx r.b) (hx r.c) hd (by omega)
  have h0 := ha.mul hg0
  have h1 := ha.mul hg1
  have h2 := ha.mul hg2
  have h0' := gate_derivative (j = r.a) _ _ _ h0
  have h1' := gate_derivative (j = r.b) _ _ _ h1
  have h2' := gate_derivative (j = r.c) _ _ _ h2
  simpa [pull,pullTangent,addAt,localJet,localHvp,gradientReal] using
    (((hw j).fun_add h0').fun_add h1').fun_add h2'

noncomputable def reverseTangent : Tape n m → Env n → Env n → Env m → Env m → Env n
  | .done, _, _, _, dw => dw
  | .step r rest, x, d, w, dw =>
    let x' := Fin.snoc x (value r x)
    let d' := Fin.snoc d (tangent r x d)
    let g := reverse rest x' w
    let dg := reverseTangent rest x' d' w dw
    pullTangent r x d (g (Fin.last _)) (dg (Fin.last _)) (tail dg)

/-- Whole reverse-tangent sweep differentiates the whole exact reverse sweep.
The seed weights can themselves vary along the curve. -/
theorem reverse_derivative (t : Tape n m) (x : ℝ → Env n) (d : Env n)
    (w : ℝ → Env m) (dw : Env m) (s : ℝ)
    (hx : ∀ i, HasDerivAt (fun u => x u i) (d i) s)
    (hw : ∀ i, HasDerivAt (fun u => w u i) (dw i) s)
    (hd : domains t (x s)) :
    ∀ j, HasDerivAt (fun u => reverse t (x u) (w u) j) (reverseTangent t (x s) d (w s) dw j) s := by
  induction t with
  | done => exact hw
  | step r rest ih =>
    unfold domains at hd
    let y : ℝ → Env _ := fun u => Fin.snoc (x u) (value r (x u))
    let dy : Env _ := Fin.snoc d (tangent r (x s) d)
    have hy : ∀ i, HasDerivAt (fun u => y u i) (dy i) s := by
      intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa [y,dy,value,tangent,localJet,gradientReal] using
          localReal_first r.op.val (fun u => x u r.a) (fun u => x u r.b) (fun u => x u r.c)
            (d r.a) (d r.b) (d r.c) s (hx r.a) (hx r.b) (hx r.c) hd.1 (by omega)
      · simpa [y,dy] using hx k
    have hg := ih y dy w dw hy hw hd.2
    intro j
    simp only [reverse,reverseTangent]
    exact pull_derivative r x d
      (fun u => reverse rest (y u) (w u) (Fin.last _))
      (reverseTangent rest (y s) dy (w s) dw (Fin.last _))
      (fun u => tail (reverse rest (y u) (w u)))
      (tail (reverseTangent rest (y s) dy (w s) dw))
      s hx (hg (Fin.last _)) (fun k => hg k.castSucc) hd.1 j

noncomputable def hvp (t : Tape n m) (x d : Env n) (output : Fin m) : Env n :=
  reverseTangent t x d (unit output) (fun _ => 0)

/-- The exact forward-over-reverse algorithm is the derivative of the exact
reverse gradient; gradient_coordinate independently identifies its entries
with the classical first partials on the admitted domains. -/
theorem hvp_derivative (t : Tape n m) (x d : Env n) (output : Fin m) (j : Fin n)
    (hd : domains t x) :
    HasDerivAt (fun s : ℝ => gradient t (fun k => x k+s*d k) output j)
      (hvp t x d output j) 0 := by
  have hx : ∀ k, HasDerivAt (fun s : ℝ => x k+s*d k) (d k) 0 := by
    intro k
    simpa using ((hasDerivAt_id 0).mul_const (d k)).const_add (x k)
  have h := reverse_derivative t (fun s k => x k+s*d k) d (fun _ => unit output) (fun _ => 0) 0 hx
    (fun k => hasDerivAt_const 0 (unit output k)) (by simpa using hd) j
  simpa [gradient,hvp] using h

noncomputable def classicalGradient (t : Tape n m) (x : Env n) (output : Fin m) (j : Fin n) : ℝ :=
  deriv (fun s : ℝ => eval t (fun k => x k+s*unit j k) output) 0

theorem classical_gradient (t : Tape n m) (x : Env n) (output : Fin m) (j : Fin n)
    (hd : domains t x) : classicalGradient t x output j = gradient t x output j :=
  (gradient_coordinate t x output hd j).deriv

/-- Classical HVP on any curve with valid domains in a neighborhood. -/
theorem classical_hvp (t : Tape n m) (x d : Env n) (output : Fin m) (j : Fin n)
    (hd : domains t x) (hn : ∀ᶠ s : ℝ in nhds 0, domains t (fun k => x k+s*d k)) :
    HasDerivAt (fun s : ℝ => classicalGradient t (fun k => x k+s*d k) output j)
      (hvp t x d output j) 0 := by
  apply (hvp_derivative t x d output j hd).congr_of_eventuallyEq
  filter_upwards [hn] with s h
  exact classical_gradient t _ output j h

end AxiomADResearch.NativeScalarGraphReal
