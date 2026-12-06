import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace AxiomADResearch.TypedOperator

/-- Shapes are indices of the operator type. A chain can only be constructed
when the inner dimensions agree. Fixed exact coefficients only. -/
inductive Plan (K : Type) : Nat → Nat → Type where
  | zero (m n : Nat) : Plan K m n
  | identity (n : Nat) : Plan K n n
  | dense {m n : Nat} (a : Vector (Vector K n) m) : Plan K m n
  | diagonal {n : Nat} (d : Vector K n) : Plan K n n
  | outer {m n : Nat} (u : Vector K m) (v : Vector K n) : Plan K m n
  | scale {m n : Nat} (a : K) (p : Plan K m n) : Plan K m n
  | add {m n : Nat} (p q : Plan K m n) : Plan K m n
  | chain {m k n : Nat} (p : Plan K m k) (q : Plan K k n) : Plan K m n

variable {K : Type} [Field K] {m n : Nat}

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

def denote : {m n : Nat} → Plan K m n → Matrix (Fin m) (Fin n) K
  | _, _, .zero _ _ => 0
  | _, _, .identity _ => 1
  | _, _, .dense a => fun i j => (a.get i).get j
  | _, _, .diagonal d => Matrix.diagonal d.get
  | _, _, .outer u v => fun i j => u.get i * v.get j
  | _, _, .scale a p => a • denote p
  | _, _, .add p q => denote p + denote q
  | _, _, .chain p q => denote p * denote q

/-- The runtime returns materialized vectors; shared intermediate results
of a chain, scale, outer product or sum are evaluated once. -/
def run : {m n : Nat} → Plan K m n → Vector K n → Vector K m
  | _, _, .zero _ _, _ => Vector.ofFn (fun _ => 0)
  | _, _, .identity _, x => x
  | _, _, .dense a, x => Vector.ofFn (fun i => dotProduct (a.get i).get x.get)
  | _, _, .diagonal d, x => Vector.ofFn (fun i => d.get i * x.get i)
  | _, _, .outer u v, x =>
    let t := dotProduct v.get x.get
    Vector.ofFn (fun i => u.get i * t)
  | _, _, .scale a p, x =>
    let y := run p x
    Vector.ofFn (fun i => a * y.get i)
  | _, _, .add p q, x =>
    let y := run p x
    let z := run q x
    Vector.ofFn (fun i => y.get i + z.get i)
  | _, _, .chain p q, x => run p (run q x)

/-- Exact semantics of the actual materializing interpreter, for every shape. -/
theorem run_sound (p : Plan K m n) (x : Vector K n) :
    (run p x).get = (denote p).mulVec x.get := by
  induction p with
  | zero m n => funext i; simp [run, denote, get_ofFn']
  | identity n => simp [run, denote]
  | dense a => funext i; simp [run, denote, Matrix.mulVec, get_ofFn']
  | diagonal d =>
    funext i
    rw [show (run (.diagonal d) x).get i = d.get i * x.get i from get_ofFn' _ i]
    exact (Matrix.mulVec_diagonal d.get x.get i).symm
  | outer u v =>
    funext i
    simp only [run, denote, get_ofFn', Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  | scale a p ih =>
    funext i
    simp only [run, denote, get_ofFn', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [congrFun (ih x) i]
  | add p q hp hq =>
    funext i
    simp only [run, denote, get_ofFn', Matrix.add_mulVec, Pi.add_apply]
    rw [congrFun (hp x) i, congrFun (hq x) i]
  | chain p q hp hq =>
    simp only [run, denote]
    rw [hp, hq, Matrix.mulVec_mulVec]

/-- Transpose the plan structurally, rather than forming its full matrix. -/
def adjoint : {m n : Nat} → Plan K m n → Plan K n m
  | _, _, .zero m n => .zero n m
  | _, _, .identity n => .identity n
  | _, _, .dense a => .dense (Vector.ofFn (fun j => Vector.ofFn (fun i => (a.get i).get j)))
  | _, _, .diagonal d => .diagonal d
  | _, _, .outer u v => .outer v u
  | _, _, .scale a p => .scale a (adjoint p)
  | _, _, .add p q => .add (adjoint p) (adjoint q)
  | _, _, .chain p q => .chain (adjoint q) (adjoint p)

theorem adjoint_sound (p : Plan K m n) : denote (adjoint p) = (denote p).transpose := by
  induction p with
  | zero m n => simp [adjoint, denote]
  | identity n => simp [adjoint, denote]
  | dense a => ext i j; simp [adjoint, denote, get_ofFn', Matrix.transpose]
  | diagonal d =>
    ext i j
    by_cases h : i = j
    · subst j; rfl
    · simp [adjoint, denote, Matrix.transpose_apply, Matrix.diagonal, h, Ne.symm h]
  | outer u v => ext i j; simp [adjoint, denote, Matrix.transpose, mul_comm]
  | scale a p ih => simp [adjoint, denote, ih]
  | add p q hp hq => simp [adjoint, denote, hp, hq]
  | chain p q hp hq => simp [adjoint, denote, hp, hq, Matrix.transpose_mul]

/-- Correctness of the executed transpose action, not merely a matrix identity. -/
theorem reverse_action (p : Plan K m n) (x : Vector K n) (w : Vector K m) :
    dotProduct (run p x).get w.get = dotProduct x.get (run (adjoint p) w).get := by
  rw [run_sound, run_sound, adjoint_sound, dotProduct_comm ((denote p).mulVec x.get) w.get]
  exact (Matrix.dotProduct_transpose_mulVec _ _ _).symm

/-- Share a single application when the same fixed operator appears twice. -/
def shareScale (a b : K) (p : Plan K m n) : Plan K m n := .scale (a+b) p

theorem share_scale_sound (a b : K) (p : Plan K m n) (x : Vector K n) :
    run (shareScale a b p) x = run (.add (.scale a p) (.scale b p)) x := by
  apply Vector.ext
  intro i hi
  change (run (shareScale a b p) x).get ⟨i,hi⟩ = (run (.add (.scale a p) (.scale b p)) x).get ⟨i,hi⟩
  simp only [shareScale, run, get_ofFn']
  ring

/-- Fuse nested scalar multipliers and remove a multiplier of one. -/
def smartScale [DecidableEq K] (a : K) (p : Plan K m n) : Plan K m n :=
  if a = 0 then .zero m n else if a = 1 then p else
  match p with
  | .scale b q => .scale (a*b) q
  | q => .scale a q

theorem smart_scale_sound [DecidableEq K] (a : K) (p : Plan K m n) :
    denote (smartScale a p) = denote (.scale a p) := by
  unfold smartScale
  split
  · rename_i h; subst a; simp [denote]
  · split
    · rename_i h; subst a; simp [denote]
    · cases p <;> simp [denote, mul_smul]

/-- Bottom-up optimization over every constructor. Exact semantics only. -/
def optimize [DecidableEq K] : {m n : Nat} → Plan K m n → Plan K m n
  | _, _, .scale a p => smartScale a (optimize p)
  | _, _, .add p q => .add (optimize p) (optimize q)
  | _, _, .chain p q => .chain (optimize p) (optimize q)
  | _, _, p => p

theorem optimize_sound [DecidableEq K] (p : Plan K m n) : denote (optimize p) = denote p := by
  induction p with
  | scale a p ih => simp only [optimize, smart_scale_sound, denote, ih]
  | add p q hp hq => simp only [optimize, denote, hp, hq]
  | chain p q hp hq => simp only [optimize, denote, hp, hq]
  | zero m n => rfl
  | identity n => rfl
  | dense a => rfl
  | diagonal d => rfl
  | outer u v => rfl

theorem optimize_run [DecidableEq K] (p : Plan K m n) (x : Vector K n) :
    run (optimize p) x = run p x := by
  apply Vector.ext
  intro i hi
  change (run (optimize p) x).get ⟨i,hi⟩ = (run p x).get ⟨i,hi⟩
  rw [run_sound, run_sound, optimize_sound]

theorem optimize_reverse [DecidableEq K] (p : Plan K m n) (w : Vector K m) :
    run (adjoint (optimize p)) w = run (adjoint p) w := by
  apply Vector.ext
  intro i hi
  change (run (adjoint (optimize p)) w).get ⟨i,hi⟩ = (run (adjoint p) w).get ⟨i,hi⟩
  rw [run_sound, run_sound, adjoint_sound, adjoint_sound, optimize_sound]

#eval do
  let p : Plan ℚ 3 2 := .outer (Vector.ofFn (fun i => i.val + 1)) (Vector.ofFn (fun j => j.val + 2))
  let q : Plan ℚ 2 2 := .diagonal (Vector.ofFn (fun i => i.val + 2))
  let r := Plan.chain p q
  let x : Vector ℚ 2 := Vector.ofFn (fun _ => 1)
  unless (run r x).get 2 == 39 do throw (IO.userError "typed composition")
  unless (run (adjoint r) (Vector.ofFn (fun _ => 1))).get 1 == 54 do throw (IO.userError "typed transpose")
  unless (run (shareScale 2 3 r) x).get 2 == 195 do throw (IO.userError "shared scales")
  let fused := optimize (.scale 2 (.scale 3 r))
  unless (run fused x).get 2 == 234 do throw (IO.userError "scale fusion")
  unless (run (optimize (.scale 0 r)) x).get 2 == 0 do throw (IO.userError "zero elimination")
  IO.println "PASS typed operator execution fixtures"

end AxiomADResearch.TypedOperator
