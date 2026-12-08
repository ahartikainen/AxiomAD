import TypedScalarGraph
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace AxiomADResearch.TypedGraphDerivatives
open TypedScalarGraph

/-- The semantics of a typed input curve. Discrete registers are fixed
    throughout the curve, so selection cannot introduce a discontinuity
    in the continuous parameter under differentiation. -/
def Matches (t : Ty) (f : ℝ → Val t) (j : JVal t) (s : ℝ) : Prop :=
  match t with
  | .real => f s = j.v ∧ HasDerivAt f j.d s
  | .integer | .boolean | .category _ => ∀ r, f r = j

def EnvMatches (curve : ℝ → Env Γ) (env : JEnv Γ) (s : ℝ) : Prop :=
  ∀ t (r : Ref Γ t), Matches t (fun u => curve u t r) (env t r) s

theorem matches_value (t : Ty) (f : ℝ → Val t) (j : JVal t) (s : ℝ)
    (h : Matches t f j s) : f s = primal t j := by
  cases t
  · exact h.1
  · exact h s
  · exact h s
  · exact h s

theorem const_matches (t : Ty) (v : Val t) (s : ℝ) :
    Matches t (fun _ => v) (liftConst t v) s := by
  cases t
  · exact ⟨rfl, hasDerivAt_const s v⟩
  · intro r; rfl
  · intro r; rfl
  · intro r; rfl

/-- This theorem establishes the classical first derivative, not only an
    identity between two implementations of dual-number arithmetic. -/
theorem eval_matches (curve : ℝ → Env Γ) (env : JEnv Γ) (s : ℝ)
    (h : EnvMatches curve env s) (e : Expr Γ t) :
    Matches t (fun u => eval (curve u) e) (evalJ env e) s := by
  induction e with
  | reg r => exact h _ r
  | lit v => exact const_matches _ v s
  | add a b ia ib =>
    change (eval (curve s) a = (evalJ env a).v) ∧ HasDerivAt _ (evalJ env a).d s at ia
    change (eval (curve s) b = (evalJ env b).v) ∧ HasDerivAt _ (evalJ env b).d s at ib
    exact ⟨congrArg₂ (·+·) ia.1 ib.1, ia.2.add ib.2⟩
  | mul a b ia ib =>
    change (eval (curve s) a = (evalJ env a).v) ∧ HasDerivAt _ (evalJ env a).d s at ia
    change (eval (curve s) b = (evalJ env b).v) ∧ HasDerivAt _ (evalJ env b).d s at ib
    refine ⟨congrArg₂ (·*·) ia.1 ib.1, ?_⟩
    have hd := ia.2.mul ib.2
    rw [ia.1, ib.1] at hd
    exact hd
  | neg a ia =>
    exact ⟨congrArg Neg.neg ia.1, ia.2.neg⟩
  | iadd a b ia ib =>
    intro u
    exact congrArg₂ (·+·) (ia u) (ib u)
  | intReal a ia =>
    have he : (fun u => eval (curve u) (.intReal a)) = fun _ => (evalJ env a : ℝ) := by
      funext u
      exact congrArg (fun x : Int => (x : ℝ)) (ia u)
    rw [he]
    exact ⟨rfl, hasDerivAt_const s _⟩
  | catEq a b ia ib =>
    intro u
    simp only [eval, evalJ, ia u, ib u]
  | not a ia =>
    intro u
    exact congrArg Bool.not (ia u)
  | select c a b ic ia ib =>
    have he : (fun u => eval (curve u) (.select c a b)) =
        fun u => if evalJ env c then eval (curve u) a else eval (curve u) b := by
      funext u
      simp only [eval, ic u]
    rw [he]
    cases hc : evalJ env c
    · simpa only [evalJ, hc, Bool.false_eq_true, ite_false] using ib
    · simpa only [evalJ, hc, ite_true] using ia

/-- Extending the curve and jet environments by one SSA instruction
    preserves the derivative invariant for every register. -/
theorem extend_matches (curve : ℝ → Env Γ) (env : JEnv Γ) (s : ℝ)
    (h : EnvMatches curve env s) (e : Expr Γ t) :
    EnvMatches (fun u => extend (curve u) (eval (curve u) e)) (extendJ env (evalJ env e)) s := by
  intro ty r
  cases r with
  | here => exact eval_matches curve env s h e
  | there r => exact h _ r

/-- All real register tangents in the final typed tape are classical
    derivatives along the input curve. Discrete outputs remain fixed. -/
theorem run_matches (curve : ℝ → Env Γ) (env : JEnv Γ) (s : ℝ)
    (h : EnvMatches curve env s) (t : Tape Γ Δ) :
    EnvMatches (fun u => run (curve u) t) (runJ env t) s := by
  induction t with
  | done => exact h
  | step e rest ih => exact ih _ _ (extend_matches curve env s h e)

theorem run_real_derivative (curve : ℝ → Env Γ) (env : JEnv Γ) (s : ℝ)
    (h : EnvMatches curve env s) (t : Tape Γ Δ) (r : Ref Δ .real) :
    HasDerivAt (fun u => run (curve u) t .real r) (runJ env t .real r).d s :=
  (run_matches curve env s h t .real r).2

/-- Discrete outputs are constant along the differentiating curve. -/
theorem run_discrete_fixed (curve : ℝ → Env Γ) (env : JEnv Γ) (s : ℝ)
    (h : EnvMatches curve env s) (t : Tape Γ Δ) (ty : Ty) (ht : ty ≠ .real)
    (r : Ref Δ ty) (u : ℝ) : run (curve u) t ty r = primal ty (runJ env t ty r) := by
  have hm := run_matches curve env s h t ty r
  cases ty
  · contradiction
  · exact hm u
  · exact hm u
  · exact hm u

/-- Along a second curve, the primal changes with tangent u and the first
    tangent changes with the mixed term m. This is the invariant for
    differentiating a first-order jet. -/
def Along (ty : Ty) (f : ℝ → JVal ty) (j : JVal ty) (s : ℝ) : Prop :=
  match ty with
  | .real => (f s).v = j.v ∧ (f s).d = j.d ∧
      HasDerivAt (fun u => (f u).v) j.u s ∧ HasDerivAt (fun u => (f u).d) j.m s
  | .integer | .boolean | .category _ => ∀ r, f r = j

def EnvAlong (curve : ℝ → JEnv Γ) (env : JEnv Γ) (s : ℝ) : Prop :=
  ∀ ty (r : Ref Γ ty), Along ty (fun u => curve u ty r) (env ty r) s

theorem along_const (ty : Ty) (v : Val ty) (s : ℝ) :
    Along ty (fun _ => liftConst ty v) (liftConst ty v) s := by
  cases ty
  · exact ⟨rfl,rfl,hasDerivAt_const s _,hasDerivAt_const s _⟩
  · intro r; rfl
  · intro r; rfl
  · intro r; rfl

theorem along_add (a b : ℝ → Jet) (x y : Jet) (s : ℝ)
    (ha : Along .real a x s) (hb : Along .real b y s) :
    Along .real (fun u => (a u).add (b u)) (x.add y) s :=
  ⟨congrArg₂ (·+·) ha.1 hb.1, congrArg₂ (·+·) ha.2.1 hb.2.1,
    ha.2.2.1.add hb.2.2.1,ha.2.2.2.add hb.2.2.2⟩

theorem along_mul (a b : ℝ → Jet) (x y : Jet) (s : ℝ)
    (ha : Along .real a x s) (hb : Along .real b y s) :
    Along .real (fun u => (a u).mul (b u)) (x.mul y) s := by
  rcases ha with ⟨hav,had,hau,ham⟩
  rcases hb with ⟨hbv,hbd,hbu,hbm⟩
  refine ⟨congrArg₂ (·*·) hav hbv,?_,?_,?_⟩
  · change (a s).d*(b s).v+(a s).v*(b s).d = x.d*y.v+x.v*y.d
    rw [hav,had,hbv,hbd]
  · have h := hau.mul hbu
    rw [hav,hbv] at h
    exact h
  · have h := (ham.mul hbu).add (hau.mul hbm)
    rw [hav,had,hbv,hbd] at h
    change HasDerivAt (fun u => (a u).d*(b u).v+(a u).v*(b u).d)
      (x.m*y.v+x.d*y.u+x.u*y.d+x.v*y.m) s
    convert h using 1; ring

theorem eval_along (curve : ℝ → JEnv Γ) (env : JEnv Γ) (s : ℝ)
    (h : EnvAlong curve env s) (e : Expr Γ ty) :
    Along ty (fun u => evalJ (curve u) e) (evalJ env e) s := by
  induction e with
  | reg r => exact h _ r
  | lit v => exact along_const _ v s
  | add a b ia ib => exact along_add _ _ _ _ s ia ib
  | mul a b ia ib => exact along_mul _ _ _ _ s ia ib
  | neg a ia => exact ⟨congrArg Neg.neg ia.1,congrArg Neg.neg ia.2.1,ia.2.2.1.neg,ia.2.2.2.neg⟩
  | iadd a b ia ib => intro u; exact congrArg₂ (·+·) (ia u) (ib u)
  | intReal a ia =>
    have he : (fun u => evalJ (curve u) (.intReal a)) = fun _ => Jet.constant (evalJ env a : ℝ) := by
      funext u
      simp only [evalJ, ia u]
    rw [he]
    exact along_const .real _ s
  | catEq a b ia ib => intro u; simp only [evalJ, ia u, ib u]
  | not a ia => intro u; exact congrArg Bool.not (ia u)
  | select c a b ic ia ib =>
    have he : (fun u => evalJ (curve u) (.select c a b)) =
        fun u => if evalJ env c then evalJ (curve u) a else evalJ (curve u) b := by
      funext u
      simp only [evalJ, ic u]
    rw [he]
    cases hc : evalJ env c
    · simpa only [evalJ, hc, Bool.false_eq_true, ite_false] using ib
    · simpa only [evalJ, hc, ite_true] using ia

theorem extend_along (curve : ℝ → JEnv Γ) (env : JEnv Γ) (s : ℝ)
    (h : EnvAlong curve env s) (e : Expr Γ ty) :
    EnvAlong (fun u => extendJ (curve u) (evalJ (curve u) e)) (extendJ env (evalJ env e)) s := by
  intro t r
  cases r with
  | here => exact eval_along curve env s h e
  | there r => exact h _ r

theorem run_along (curve : ℝ → JEnv Γ) (env : JEnv Γ) (s : ℝ)
    (h : EnvAlong curve env s) (t : Tape Γ Δ) :
    EnvAlong (fun u => runJ (curve u) t) (runJ env t) s := by
  induction t with
  | done => exact h
  | step e rest ih => exact ih _ _ (extend_along curve env s h e)

/-- Mixed derivative of the mathematical tape, not merely a formal jet
    product rule. `first` supplies genuine first derivatives on the first
    curve, and `second` supplies genuine derivatives of those input jets
    along the second curve. -/
theorem run_mixed_derivative (curve : ℝ → ℝ → Env Γ) (jets : ℝ → JEnv Γ)
    (env : JEnv Γ) (s t : ℝ) (first : ∀ u, EnvMatches (curve u) (jets u) t)
    (second : EnvAlong jets env s) (tape : Tape Γ Δ) (r : Ref Δ .real) :
    HasDerivAt (fun u => deriv (fun v => run (curve u v) tape .real r) t)
      (runJ env tape .real r).m s := by
  have he : (fun u => deriv (fun v => run (curve u v) tape .real r) t) =
      fun u => (runJ (jets u) tape .real r).d := by
    funext u
    exact (run_real_derivative (curve u) (jets u) t (first u) tape r).deriv
  rw [he]
  exact (run_along jets env s second tape .real r).2.2.2

end AxiomADResearch.TypedGraphDerivatives
