import AxiomAD.Expr

/-! Small proof-checked real/algebraic rewrites. The planner may choose not to
apply these rules under a floating-point policy. -/
namespace AxiomAD.Expr

variable {R : Type} [Lean.Grind.CommRing R]
local instance : IntCast R := Lean.Grind.Ring.intCast

@[simp] theorem eval_zero (x : Env R) : eval x (.lit 0) = 0 :=
  Lean.Grind.Ring.intCast_ofNat 0

@[simp] theorem eval_one (x : Env R) : eval x (.lit 1) = 1 :=
  Lean.Grind.Ring.intCast_ofNat 1

@[simp] theorem eval_two (x : Env R) : eval x (.lit 2) = 2 :=
  Lean.Grind.Ring.intCast_ofNat 2

/-- Factor terms with a shared left or right operand, even when the shared
expression was not present as a subexpression of the original sum. -/
def factorAdd (a b : Expr) : Expr :=
  match a, b with
  | .mul p q, .mul r s =>
    if p = r then .mul p (.add q s)
    else if q = s then .mul (.add p r) q
    else if p = s then .mul p (.add q r)
    else if q = r then .mul (.add p s) q
    else .add a b
  | _, _ => .add a b

theorem factorAdd_sound (a b : Expr) (x : Env R) :
    eval x (factorAdd a b) = eval x (.add a b) := by
  cases a <;> cases b <;> simp [factorAdd, eval]
  split <;> rename_i h
  · subst_vars; simp [eval]; grind
  · split <;> rename_i h₂
    · subst_vars; simp [eval]; grind
    · split <;> rename_i h₃
      · subst_vars; simp [eval]; grind
      · split <;> rename_i h₄
        · subst_vars; simp [eval]; grind
        · rfl

def smartAdd (a b : Expr) : Expr :=
  if a = .lit 0 then b
  else if b = .lit 0 then a
  else if a = .neg b ∨ b = .neg a then .lit 0
  else if a = b then .mul (.lit 2) a
  else factorAdd a b

theorem smartAdd_sound (a b : Expr) (x : Env R) :
    eval x (smartAdd a b) = eval x (.add a b) := by
  unfold smartAdd
  split <;> rename_i h
  · subst_vars; simp [eval]; grind
  · split <;> rename_i h₂
    · subst_vars; simp [eval]; grind
    · split <;> rename_i h₃
      · rcases h₃ with h₃ | h₃ <;> subst_vars <;> simp [eval] <;> grind
      · split <;> rename_i h₄
        · subst_vars; simp [eval]; grind
        · exact factorAdd_sound a b x

def smartMul (a b : Expr) : Expr :=
  if a = .lit 0 ∨ b = .lit 0 then .lit 0
  else if a = .lit 1 then b
  else if b = .lit 1 then a
  else .mul a b

theorem smartMul_sound (a b : Expr) (x : Env R) :
    eval x (smartMul a b) = eval x (.mul a b) := by
  unfold smartMul
  split <;> rename_i h
  · rcases h with h | h <;> subst_vars <;> simp [eval] <;> grind
  · split <;> rename_i h₂
    · subst_vars; simp [eval]; grind
    · split <;> rename_i h₃
      · subst_vars; simp [eval]; grind
      · rfl

def smartNeg (a : Expr) : Expr :=
  match a with
  | .neg b => b
  | _ => if a = .lit 0 then .lit 0 else .neg a

theorem smartNeg_sound (a : Expr) (x : Env R) :
    eval x (smartNeg a) = eval x (.neg a) := by
  cases a <;> simp [smartNeg, eval]
  all_goals first | (split <;> rename_i h <;> simp_all [eval] <;> grind) | grind

/-- Bottom-up structural simplification. No unbounded rewrite search. -/
def simplify : Expr → Expr
  | .add a b => smartAdd a.simplify b.simplify
  | .mul a b => smartMul a.simplify b.simplify
  | .neg a => smartNeg a.simplify
  | a => a

theorem simplify_sound (e : Expr) (x : Env R) : eval x e.simplify = eval x e := by
  induction e <;> simp_all [simplify, smartAdd_sound, smartMul_sound, smartNeg_sound, eval]

/-- Each real/algebraic rewrite also preserves the formal first-order jet. -/
theorem factorAdd_jet (a b : Expr) (x v : Env R) :
    jet x v (factorAdd a b) = jet x v (.add a b) := by
  cases a <;> cases b <;> simp [factorAdd, jet]
  split <;> rename_i h
  · subst_vars; simp [jet]; (first | constructor | apply Prod.ext) <;> grind
  · split <;> rename_i h₂
    · subst_vars; simp [jet]; (first | constructor | apply Prod.ext) <;> grind
    · split <;> rename_i h₃
      · subst_vars; simp [jet]; (first | constructor | apply Prod.ext) <;> grind
      · split <;> rename_i h₄
        · subst_vars; simp [jet]; (first | constructor | apply Prod.ext) <;> grind
        · rfl

theorem smartAdd_jet (a b : Expr) (x v : Env R) :
    jet x v (smartAdd a b) = jet x v (.add a b) := by
  unfold smartAdd
  split <;> rename_i h
  · subst_vars; simp [jet]; (first | constructor | apply Prod.ext) <;> grind
  · split <;> rename_i h₂
    · subst_vars; simp [jet]; (first | constructor | apply Prod.ext) <;> grind
    · split <;> rename_i h₃
      · rcases h₃ with h₃ | h₃ <;> subst_vars <;>
          simp [jet] <;> (first | constructor | apply Prod.ext) <;> grind
      · split <;> rename_i h₄
        · subst_vars; simp [jet]; (first | constructor | apply Prod.ext) <;> grind
        · exact factorAdd_jet a b x v

theorem smartMul_jet (a b : Expr) (x v : Env R) :
    jet x v (smartMul a b) = jet x v (.mul a b) := by
  unfold smartMul
  split <;> rename_i h
  · rcases h with h | h <;> subst_vars <;>
      simp [jet] <;> (first | constructor | apply Prod.ext) <;> grind
  · split <;> rename_i h₂
    · subst_vars; simp [jet]; (first | constructor | apply Prod.ext) <;> grind
    · split <;> rename_i h₃
      · subst_vars; simp [jet]; (first | constructor | apply Prod.ext) <;> grind
      · rfl

theorem smartNeg_jet (a : Expr) (x v : Env R) :
    jet x v (smartNeg a) = jet x v (.neg a) := by
  cases a with
  | lit c =>
    by_cases h : c = 0
    · subst c; simp [smartNeg, jet]; constructor <;> grind
    · simp [smartNeg, h, jet]
  | input i => rfl
  | add a b => rfl
  | mul a b => rfl
  | neg a =>
    simp [smartNeg, jet]
    apply Prod.ext <;> grind

theorem simplify_jet (e : Expr) (x v : Env R) : jet x v e.simplify = jet x v e := by
  induction e <;> simp_all [simplify, smartAdd_jet, smartMul_jet, smartNeg_jet, jet]

def foldAdd (a b : Expr) : Expr :=
  match a, b with
  | .lit c, .lit d => .lit (c+d)
  | _, _ => .add a b

def foldMul (a b : Expr) : Expr :=
  match a, b with
  | .lit c, .lit d => .lit (c*d)
  | _, _ => .mul a b

def foldNeg (a : Expr) : Expr :=
  match a with
  | .lit c => .lit (-c)
  | _ => .neg a

theorem foldAdd_jet (a b : Expr) (x v : Env R) : jet x v (foldAdd a b) = jet x v (.add a b) := by
  cases a <;> cases b <;> simp [foldAdd, jet]
  constructor <;> grind

theorem foldMul_jet (a b : Expr) (x v : Env R) : jet x v (foldMul a b) = jet x v (.mul a b) := by
  cases a <;> cases b <;> simp [foldMul, jet]
  constructor <;> grind

theorem foldNeg_jet (a : Expr) (x v : Env R) : jet x v (foldNeg a) = jet x v (.neg a) := by
  cases a <;> simp [foldNeg, jet]
  constructor <;> grind

def foldConstants : Expr → Expr
  | .add a b => foldAdd a.foldConstants b.foldConstants
  | .mul a b => foldMul a.foldConstants b.foldConstants
  | .neg a => foldNeg a.foldConstants
  | a => a

theorem foldConstants_jet (e : Expr) (x v : Env R) : jet x v e.foldConstants = jet x v e := by
  induction e <;> simp_all [foldConstants, foldAdd_jet, foldMul_jet, foldNeg_jet, jet]

def optimize (e : Expr) : Expr := e.foldConstants.simplify.foldConstants

theorem optimize_jet (e : Expr) (x v : Env R) : jet x v e.optimize = jet x v e := by
  simp [optimize, foldConstants_jet, simplify_jet]

theorem optimize_sound (e : Expr) (x : Env R) : eval x e.optimize = eval x e := by
  have h := congrArg Prod.fst (optimize_jet e x x)
  simpa [jet_primal] using h

/-- Partial evaluation of data-bound integer inputs; unbound inputs stay active. -/
def specialize (data : Nat → Option Int) (e : Expr) : Expr :=
  (e.subst (fun i => match data i with | some c => .lit c | none => .input i)).optimize

theorem specialize_sound (e : Expr) (data : Nat → Option Int) (x : Env R) :
    eval x (e.specialize data) = eval (fun i => match data i with
      | some c => eval x (.lit c) | none => x i) e := by
  rw [specialize, optimize_sound, eval_subst]
  congr 1
  funext i
  cases data i <;> rfl

end AxiomAD.Expr
