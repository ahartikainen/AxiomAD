import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace AxiomADResearch.TypedScalarGraph

/-- Semantic types, not storage formats. A category carries its cardinality. -/
inductive Ty where
  | real | integer | boolean | category (n : Nat)
  deriving DecidableEq, Repr

abbrev Val : Ty → Type
  | .real => ℝ
  | .integer => Int
  | .boolean => Bool
  | .category n => Fin n

/-- De Bruijn register references. Their type and index are both checked by Lean. -/
inductive Ref : List Ty → Ty → Type where
  | here : Ref (t :: Γ) t
  | there : Ref Γ t → Ref (s :: Γ) t

def Env (Γ : List Ty) := ∀ (t : Ty), Ref Γ t → Val t

def extend (env : Env Γ) (v : Val t) : Env (t :: Γ)
  | _, .here => v
  | _, .there r => env _ r

/-- A small typed IR. Discrete controls cannot depend on real inputs in this
    fragment. There are deliberately no implicit casts or real comparisons. -/
inductive Expr (Γ : List Ty) : Ty → Type where
  | reg : Ref Γ t → Expr Γ t
  | lit : Val t → Expr Γ t
  | add : Expr Γ .real → Expr Γ .real → Expr Γ .real
  | mul : Expr Γ .real → Expr Γ .real → Expr Γ .real
  | neg : Expr Γ .real → Expr Γ .real
  | iadd : Expr Γ .integer → Expr Γ .integer → Expr Γ .integer
  | intReal : Expr Γ .integer → Expr Γ .real
  | catEq : Expr Γ (.category n) → Expr Γ (.category n) → Expr Γ .boolean
  | not : Expr Γ .boolean → Expr Γ .boolean
  | select : Expr Γ .boolean → Expr Γ t → Expr Γ t → Expr Γ t

noncomputable def eval (env : Env Γ) : Expr Γ t → Val t
  | .reg r => env _ r
  | .lit v => v
  | .add a b => eval env a + eval env b
  | .mul a b => eval env a * eval env b
  | .neg a => -eval env a
  | .iadd a b => eval env a + eval env b
  | .intReal a => (eval env a : ℝ)
  | .catEq a b => decide (eval env a = eval env b)
  | .not a => !(eval env a)
  | .select c a b => if eval env c then eval env a else eval env b

/-- One scalar SSA instruction appends one typed register; references can only
    read inputs or preceding instructions. -/
inductive Tape : List Ty → List Ty → Type where
  | done : Tape Γ Γ
  | step : Expr Γ t → Tape (t :: Γ) Δ → Tape Γ Δ

noncomputable def run (env : Env Γ) : Tape Γ Δ → Env Δ
  | .done => env
  | .step e rest => run (extend env (eval env e)) rest

/-- Mixed directional jet: the two first derivatives and their mixed term. -/
structure Jet where
  v : ℝ
  d : ℝ
  u : ℝ
  m : ℝ

noncomputable def Jet.constant (x : ℝ) : Jet := ⟨x, 0, 0, 0⟩
noncomputable def Jet.add (a b : Jet) : Jet :=
  ⟨a.v+b.v, a.d+b.d, a.u+b.u, a.m+b.m⟩
noncomputable def Jet.mul (a b : Jet) : Jet :=
  ⟨a.v*b.v, a.d*b.v+a.v*b.d, a.u*b.v+a.v*b.u,
    a.m*b.v+a.d*b.u+a.u*b.d+a.v*b.m⟩
noncomputable def Jet.neg (a : Jet) : Jet := ⟨-a.v,-a.d,-a.u,-a.m⟩

abbrev JVal : Ty → Type
  | .real => Jet
  | t => Val t

def primal : (t : Ty) → JVal t → Val t
  | .real, j => j.v
  | .integer, j => j
  | .boolean, j => j
  | .category _, j => j

noncomputable def liftConst : (t : Ty) → Val t → JVal t
  | .real, v => Jet.constant v
  | .integer, v => v
  | .boolean, v => v
  | .category _, v => v

def JEnv (Γ : List Ty) := ∀ (t : Ty), Ref Γ t → JVal t

def project (env : JEnv Γ) : Env Γ := fun t r => primal t (env _ r)

def extendJ (env : JEnv Γ) (v : JVal t) : JEnv (t :: Γ)
  | _, .here => v
  | _, .there r => env _ r

noncomputable def evalJ (env : JEnv Γ) : Expr Γ t → JVal t
  | .reg r => env _ r
  | @Expr.lit _ t v => liftConst t v
  | .add a b => Jet.add (evalJ env a) (evalJ env b)
  | .mul a b => Jet.mul (evalJ env a) (evalJ env b)
  | .neg a => Jet.neg (evalJ env a)
  | .iadd a b => evalJ env a + evalJ env b
  | .intReal a => Jet.constant (evalJ env a : ℝ)
  | .catEq a b => decide (evalJ env a = evalJ env b)
  | .not a => !(evalJ env a)
  | .select c a b => if evalJ env c then evalJ env a else evalJ env b

theorem primal_const (t : Ty) (v : Val t) : primal t (liftConst t v) = v := by
  cases t <;> rfl

theorem project_extend (env : JEnv Γ) (v : JVal t) :
    project (extendJ env v) = extend (project env) (primal t v) := by
  funext s r
  cases r <;> rfl

/-- The derivative interpreter preserves the value semantics for every type. -/
theorem evalJ_primal (env : JEnv Γ) (e : Expr Γ t) :
    primal t (evalJ env e) = eval (project env) e := by
  induction e with
  | reg r => rfl
  | lit v => exact primal_const _ _
  | add a b ia ib => simpa [evalJ, eval, primal, Jet.add] using congrArg₂ (· + ·) ia ib
  | mul a b ia ib => simpa [evalJ, eval, primal, Jet.mul] using congrArg₂ (· * ·) ia ib
  | neg a ia => simpa [evalJ, eval, primal, Jet.neg] using congrArg Neg.neg ia
  | iadd a b ia ib => simpa [evalJ, eval, primal] using congrArg₂ (· + ·) ia ib
  | intReal a ia => simpa [evalJ, eval, primal, Jet.constant] using congrArg (fun x : Int => (x : ℝ)) ia
  | catEq a b ia ib =>
    change decide (evalJ env a = evalJ env b) = decide (eval (project env) a = eval (project env) b)
    rw [← ia, ← ib]
    rfl
  | not a ia => simpa [evalJ, eval, primal] using congrArg Bool.not ia
  | select c a b ic ia ib =>
    change evalJ env c = eval (project env) c at ic
    simp only [evalJ, eval, ← ic]
    split <;> assumption

noncomputable def runJ (env : JEnv Γ) : Tape Γ Δ → JEnv Δ
  | .done => env
  | .step e rest => runJ (extendJ env (evalJ env e)) rest

/-- Whole-tape value correspondence, not just individual primitives. -/
theorem runJ_primal (env : JEnv Γ) (t : Tape Γ Δ) :
    project (runJ env t) = run (project env) t := by
  induction t with
  | done => rfl
  | step e rest ih =>
    simp only [runJ, run, ih, project_extend, evalJ_primal]

def Activity (Γ : List Ty) := ∀ (t : Ty), Ref Γ t → Bool

def extendA (a : Activity Γ) (b : Bool) : Activity (t :: Γ)
  | _, .here => b
  | _, .there r => a _ r

/-- Only real registers carry activity. A cast of a discrete integer is a
    constant for continuous differentiation. Selection is conservative in
    both branches; the condition is a discrete value. -/
def active (a : Activity Γ) : Expr Γ t → Bool
  | @Expr.reg _ .real r => a _ r
  | .reg _ => false
  | .lit _ => false
  | .add x y | .mul x y => active a x || active a y
  | .neg x => active a x
  | .iadd .. | .intReal _ | .catEq .. | .not _ => false
  | .select _ x y => active a x || active a y

def Quiet : (t : Ty) → JVal t → Prop
  | .real, j => j.d = 0 ∧ j.u = 0 ∧ j.m = 0
  | .integer, _ | .boolean, _ | .category _, _ => True

def SoundActivity (a : Activity Γ) (env : JEnv Γ) : Prop :=
  ∀ (t : Ty) (r : Ref Γ t), a _ r = false → Quiet t (env _ r)

theorem constant_quiet (t : Ty) (v : Val t) : Quiet t (liftConst t v) := by
  cases t <;> simp [Quiet, liftConst, Jet.constant]

theorem add_quiet {a b : Jet} (ha : Quiet .real a) (hb : Quiet .real b) : Quiet .real (a.add b) := by
  rcases ha with ⟨hd,hu,hm⟩
  rcases hb with ⟨hd',hu',hm'⟩
  simp [Quiet, Jet.add, hd, hu, hm, hd', hu', hm']

theorem mul_quiet {a b : Jet} (ha : Quiet .real a) (hb : Quiet .real b) : Quiet .real (a.mul b) := by
  rcases ha with ⟨hd,hu,hm⟩
  rcases hb with ⟨hd',hu',hm'⟩
  simp [Quiet, Jet.mul, hd, hu, hm, hd', hu', hm']

theorem inactive_quiet (a : Activity Γ) (env : JEnv Γ) (hs : SoundActivity a env)
    (e : Expr Γ t) (h : active a e = false) : Quiet t (evalJ env e) := by
  induction e with
  | @reg t r => cases t <;> first | exact hs _ r h | trivial
  | lit v => exact constant_quiet _ v
  | add x y ix iy =>
    have hh : active a x = false ∧ active a y = false := by simpa [active] using h
    exact add_quiet (ix hh.1) (iy hh.2)
  | mul x y ix iy =>
    have hh : active a x = false ∧ active a y = false := by simpa [active] using h
    exact mul_quiet (ix hh.1) (iy hh.2)
  | neg x ix =>
    obtain ⟨hd,hu,hm⟩ := ix h
    simp [evalJ, Quiet, Jet.neg, hd, hu, hm]
  | iadd _ _ _ _ => trivial
  | intReal _ _ => exact constant_quiet .real _
  | catEq _ _ _ _ => trivial
  | not _ _ => trivial
  | select c x y _ ix iy =>
    have hh : active a x = false ∧ active a y = false := by simpa [active] using h
    simp only [evalJ]
    split
    · exact ix hh.1
    · exact iy hh.2

def runA (a : Activity Γ) : Tape Γ Δ → Activity Δ
  | .done => a
  | .step e rest => runA (extendA a (active a e)) rest

theorem extend_sound (a : Activity Γ) (env : JEnv Γ) (hs : SoundActivity a env)
    (e : Expr Γ t) : SoundActivity (extendA a (active a e)) (extendJ env (evalJ env e)) := by
  intro s r h
  cases r with
  | here => exact inactive_quiet a env hs e h
  | there r => exact hs _ r h

/-- Pruning inactive jets is justified for every register in the final tape,
    subject only to sound input activity and this restricted typed IR. -/
theorem runA_sound (a : Activity Γ) (env : JEnv Γ) (hs : SoundActivity a env)
    (t : Tape Γ Δ) : SoundActivity (runA a t) (runJ env t) := by
  induction t with
  | done => exact hs
  | step e rest ih => exact ih _ _ (extend_sound a env hs e)

/-- Local reverse rule: the scalar pullback is the transpose of the tangent
    map. Aliased operands must accumulate both contributions. -/
theorem mul_pullback (a b da db w : ℝ) :
    w * (da*b + a*db) = (w*b)*da + (w*a)*db := by ring

theorem mul_alias_pullback (a da w : ℝ) :
    w * (da*a + a*da) = (w*a+w*a)*da := by ring

theorem add_pullback (da db w : ℝ) : w*(da+db) = w*da+w*db := by ring

/-- Mixed reverse update (forward-over-reverse product). This identity is
    the bilinear pairing needed for an HVP accumulation, not a full native
    reverse executor correspondence theorem. -/
theorem mul_mixed_pullback (a b da db ua ub ma mb w dw : ℝ) :
    dw*(ua*b+a*ub) + w*(ma*b+ua*db+da*ub+a*mb) =
      (dw*b+w*db)*ua + (dw*a+w*da)*ub + (w*b)*ma + (w*a)*mb := by ring

end AxiomADResearch.TypedScalarGraph
