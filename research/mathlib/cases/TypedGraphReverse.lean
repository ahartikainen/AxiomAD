import TypedGraphDerivatives

namespace AxiomADResearch.TypedGraphReverse
open TypedScalarGraph TypedGraphDerivatives

/-- Cotangents are indexed by the same typed register context. Discrete
    registers have zero continuous tangent and never receive a pullback. -/
inductive Cot : List Ty → Type where
  | nil : Cot []
  | cons : ℝ → Cot Γ → Cot (t :: Γ)

def zero : (Γ : List Ty) → Cot Γ
  | [] => .nil
  | _ :: Γ => .cons 0 (zero Γ)

def addAt : Cot Γ → Ref Γ t → ℝ → Cot Γ
  | .cons x xs, .here, w => .cons (x+w) xs
  | .cons x xs, .there r, w => .cons x (addAt xs r w)

def head : Cot (t :: Γ) → ℝ | .cons x _ => x
def tail : Cot (t :: Γ) → Cot Γ | .cons _ xs => xs

def tangent : (t : Ty) → JVal t → ℝ
  | .real, j => j.d
  | .integer, _ | .boolean, _ | .category _, _ => 0

def dropJ (j : JEnv (t :: Γ)) : JEnv Γ := fun _ r => j _ (.there r)

noncomputable def pair : Cot Γ → JEnv Γ → ℝ
  | .nil, _ => 0
  | @Cot.cons Γ t w g, j => w * tangent t (j t .here) + pair g (dropJ j)

theorem pair_zero (j : JEnv Γ) : pair (zero Γ) j = 0 := by
  induction Γ with
  | nil => rfl
  | cons t ts ih => simp [zero, pair, ih]

theorem pair_addAt (g : Cot Γ) (r : Ref Γ t) (w : ℝ) (j : JEnv Γ) :
    pair (addAt g r w) j = pair g j + w * tangent t (j t r) := by
  induction r with
  | here => cases g; simp only [addAt,pair]; ring
  | there r ih => cases g; simp only [addAt,pair,ih,dropJ]; ring

theorem pair_extend (g : Cot (t :: Γ)) (j : JEnv Γ) (v : JVal t) :
    pair g (extendJ j v) = head g * tangent t v + pair (tail g) j := by
  cases g; rfl

/-- Exact reverse update for an expression. The primal environment is used
    only for local Jacobians and fixed discrete branch choices. -/
noncomputable def pull (env : Env Γ) (e : Expr Γ t) (w : ℝ) (g : Cot Γ) : Cot Γ :=
  match e with
  | @Expr.reg _ .real r => addAt g r w
  | .reg _ | .lit _ => g
  | .add a b => pull env b w (pull env a w g)
  | .mul a b => pull env b (w * eval env a) (pull env a (w * eval env b) g)
  | .neg a => pull env a (-w) g
  | .iadd .. | .intReal _ | .catEq .. | .not _ => g
  | .select c a b => if eval env c then pull env a w g else pull env b w g

/-- Local pullback transposes the exact tangent map, including aliases. -/
theorem pull_pair (j : JEnv Γ) (e : Expr Γ t) (w : ℝ) (g : Cot Γ) :
    pair (pull (project j) e w g) j = pair g j + w * tangent t (evalJ j e) := by
  induction e generalizing w g with
  | @reg t r => cases t <;> simp [pull,evalJ,tangent,pair_addAt]
  | @lit t v => cases t <;> simp [pull,evalJ,liftConst,Jet.constant,tangent]
  | add a b ia ib => simp only [pull,ib,ia,evalJ,tangent,Jet.add]; ring
  | mul a b ia ib =>
    have ha := evalJ_primal j a
    have hb := evalJ_primal j b
    change (evalJ j a).v = eval (project j) a at ha
    change (evalJ j b).v = eval (project j) b at hb
    simp only [pull,ib,ia,evalJ,tangent,Jet.mul,← ha,← hb]; ring
  | neg a ia => simp only [pull,ia,evalJ,tangent,Jet.neg]; ring
  | iadd _ _ _ _ => simp [pull,tangent]
  | intReal _ _ => simp [pull,tangent,evalJ,Jet.constant]
  | catEq _ _ _ _ => simp [pull,tangent]
  | not _ _ => simp [pull,tangent]
  | select c a b ic ia ib =>
    have hc := evalJ_primal j c
    change evalJ j c = eval (project j) c at hc
    simp only [pull,evalJ,← hc]
    split <;> simp [ia,ib]

/-- Pull back a complete typed SSA tape. The recursive descent constructs
    the primal environments; unwinding consumes output cotangents once. -/
noncomputable def reverse (env : Env Γ) (t : Tape Γ Δ) (g : Cot Δ) : Cot Γ :=
  match t with
  | .done => g
  | .step e rest =>
    let r := reverse (extend env (eval env e)) rest g
    pull env e (head r) (tail r)

/-- Global transpose identity for arbitrary admitted typed tapes and seeds. -/
theorem reverse_pair (j : JEnv Γ) (t : Tape Γ Δ) (g : Cot Δ) :
    pair (reverse (project j) t g) j = pair g (runJ j t) := by
  induction t with
  | done => rfl
  | step e rest ih =>
    rw [reverse, pull_pair]
    have hp : project (extendJ j (evalJ j e)) = extend (project j) (eval (project j) e) := by
      rw [project_extend,evalJ_primal]
    rw [← hp, add_comm, ← pair_extend, ih]
    rfl

noncomputable def gradient (env : Env Γ) (t : Tape Γ Δ) (r : Ref Δ .real) : Cot Γ :=
  reverse env t (addAt (zero Δ) r 1)

theorem gradient_pair (j : JEnv Γ) (t : Tape Γ Δ) (r : Ref Δ .real) :
    pair (gradient (project j) t r) j = (runJ j t .real r).d := by
  simp [gradient,reverse_pair,pair_addAt,pair_zero,tangent]

/-- For arbitrary differentiable input curves with fixed discrete inputs,
    the reverse gradient paired with the input tangent is the classical
    derivative of the selected real output. -/
theorem gradient_derivative (curve : ℝ → Env Γ) (j : JEnv Γ) (s : ℝ)
    (h : EnvMatches curve j s) (t : Tape Γ Δ) (r : Ref Δ .real) :
    HasDerivAt (fun u => run (curve u) t .real r)
      (pair (gradient (project j) t r) j) s := by
  rw [gradient_pair]
  exact run_real_derivative curve j s h t r

end AxiomADResearch.TypedGraphReverse
