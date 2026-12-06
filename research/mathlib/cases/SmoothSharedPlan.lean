import AxiomAD.Linear
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace AxiomADResearch

open AxiomAD

/-- Research-only instruction language. All arithmetic has exact real semantics. -/
inductive SmoothOp where
  | add (a b : Nat)
  | mul (a b : Nat)
  | neg (a : Nat)
  | exp (a : Nat)
  | log (a : Nat)
  | inv (a : Nat)

namespace SmoothOp

noncomputable def eval (x : Env Real) : SmoothOp → Real
  | .add a b => x a + x b
  | .mul a b => x a * x b
  | .neg a => -x a
  | .exp a => Real.exp (x a)
  | .log a => Real.log (x a)
  | .inv a => (x a)⁻¹

noncomputable def row (x : Env Real) : SmoothOp → Row Real
  | .add a b => [(a, 1), (b, 1)]
  | .mul a b => [(a, x b), (b, x a)]
  | .neg a => [(a, -1)]
  | .exp a => [(a, Real.exp (x a))]
  | .log a => [(a, (x a)⁻¹)]
  | .inv a => [(a, -((x a)^2)⁻¹)]

def validAt (x : Env Real) : SmoothOp → Prop
  | .log a => 0 < x a
  | .inv a => x a ≠ 0
  | _ => True

theorem row_classical (op : SmoothOp) (f : Env (Real → Real))
    (d : Env Real) (t0 : Real) (hf : ∀ i, HasDerivAt (f i) (d i) t0)
    (h : validAt (fun j => f j t0) op) :
    HasDerivAt (fun t => eval (fun j => f j t) op)
      (Row.apply d (row (fun j => f j t0) op)) t0 := by
  cases op with
  | add a b => simpa [eval, row, Row.apply] using (hf a).fun_add (hf b)
  | mul a b =>
    simpa [eval, row, Row.apply, mul_comm] using (hf a).fun_mul (hf b)
  | neg a => simpa [eval, row, Row.apply] using (hf a).fun_neg
  | exp a => simpa [eval, row, Row.apply] using (hf a).exp
  | log a =>
    have hp : f a t0 ≠ 0 := ne_of_gt h
    simpa [eval, row, Row.apply, div_eq_mul_inv, mul_comm] using (hf a).log hp
  | inv a =>
    have hp : f a t0 ≠ 0 := h
    simpa [eval, row, Row.apply, div_eq_mul_inv, mul_comm] using (hf a).fun_inv hp

end SmoothOp

structure SmoothInstr where
  target : Nat
  op : SmoothOp

namespace SmoothInstr

noncomputable def run (i : SmoothInstr) (x : Env Real) : Env Real :=
  write x i.target (i.op.eval x)

noncomputable def localStep (i : SmoothInstr) (x : Env Real) : Local Real :=
  ⟨i.target, i.op.row x⟩

theorem step_classical (i : SmoothInstr) (f : Env (Real → Real))
    (d : Env Real) (t0 : Real) (hf : ∀ j, HasDerivAt (f j) (d j) t0)
    (h : i.op.validAt (fun j => f j t0)) (k : Nat) :
    HasDerivAt (fun t => i.run (fun j => f j t) k)
      ((i.localStep (fun j => f j t0)).forward d k) t0 := by
  by_cases hk : k = i.target
  · subst k
    simpa [run, localStep, Local.forward] using i.op.row_classical f d t0 hf h
  · simpa [run, localStep, Local.forward, write, hk] using hf k

end SmoothInstr

namespace SmoothProgram

noncomputable def run : List SmoothInstr → Env Real → Env Real
  | [], x => x
  | i :: rest, x => run rest (i.run x)

noncomputable def plan : List SmoothInstr → Env Real → List (Local Real)
  | [], _ => []
  | i :: rest, x => i.localStep x :: plan rest (i.run x)

noncomputable def validAt : List SmoothInstr → Env Real → Prop
  | [], _ => True
  | i :: rest, x => i.op.validAt x ∧ validAt rest (i.run x)

/-- Differentiate the sequential shared program without symbolic inlining. -/
theorem forward_classical (p : List SmoothInstr) (f : Env (Real → Real))
    (d : Env Real) (t0 : Real) (hf : ∀ j, HasDerivAt (f j) (d j) t0)
    (h : validAt p (fun j => f j t0)) (k : Nat) :
    HasDerivAt (fun t => run p (fun j => f j t) k)
      (LinearPlan.forward (plan p (fun j => f j t0)) d k) t0 := by
  induction p generalizing f d with
  | nil => exact hf k
  | cons i rest ih =>
    have hh : i.op.validAt (fun j => f j t0) ∧
        validAt rest (i.run (fun j => f j t0)) := h
    have hs : ∀ j, HasDerivAt (fun t => i.run (fun l => f l t) j)
        ((i.localStep (fun l => f l t0)).forward d j) t0 :=
      i.step_classical f d t0 hf hh.1
    exact ih (fun j t => i.run (fun l => f l t) j)
      ((i.localStep (fun l => f l t0)).forward d) hs hh.2

private theorem weighted_derivative (f : Env (Real → Real)) (d : Env Real)
    (w : Row Real) (t0 : Real) (h : ∀ i, HasDerivAt (f i) (d i) t0) :
    HasDerivAt (fun t => Row.apply (fun i => f i t) w) (Row.apply d w) t0 := by
  induction w with
  | nil => simpa [Row.apply] using (hasDerivAt_const t0 (0 : Real))
  | cons p rest ih =>
    rcases p with ⟨i,c⟩
    simpa [Row.apply] using ((h i).const_mul c).fun_add ih

/-- Reuse the production sparse reverse sweep on the new local derivative tape. -/
theorem reverse_classical (p : List SmoothInstr) (f : Env (Real → Real))
    (d : Env Real) (t0 : Real) (hf : ∀ j, HasDerivAt (f j) (d j) t0)
    (h : validAt p (fun j => f j t0)) (w : Row Real) :
    HasDerivAt (fun t => Row.apply (run p (fun j => f j t)) w)
      (Row.apply d (LinearPlan.reverse (plan p (fun j => f j t0)) w)) t0 := by
  rw [LinearPlan.reverse_sound]
  exact weighted_derivative _ _ w t0 (fun j => forward_classical p f d t0 hf h j)

end SmoothProgram

end AxiomADResearch
