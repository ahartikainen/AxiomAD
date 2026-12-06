import AxiomAD.Polynomial
import AxiomAD.Runtime

/-! Graph-native, resource-limited equivalence checking. No expression-tree
expansion is performed by the executable checker. Every accepted signature
has a kernel-checked interpretation in all exact commutative rings. -/
namespace AxiomAD

structure PolyLimits where
  maxRegisters : Nat := 4096
  maxTerms : Nat := 512
  maxDegree : Nat := 64
  maxProducts : Nat := 8192
  maxCoefficientBits : Nat := 1024
  deriving Repr

namespace Polynomial

def within (l : PolyLimits) (p : Polynomial) : Bool :=
  p.length ≤ l.maxTerms && p.all (fun (m,c) =>
    m.length ≤ l.maxDegree && c.natAbs.log2 < l.maxCoefficientBits)

def checked (l : PolyLimits) (p : Polynomial) : Option Polynomial :=
  if within l p then some p else none

theorem checked_sound (l : PolyLimits) (p q : Polynomial) (h : checked l p = some q) : p = q := by
  unfold checked at h; split at h <;> simp_all

end Polynomial

namespace Op

def polynomial (s : Env Polynomial) : Op → Polynomial
  | .lit c => Polynomial.constant c
  | .add a b => Polynomial.add (s a) (s b)
  | .mul a b => Polynomial.mul (s a) (s b)
  | .neg a => Polynomial.neg (s a)

def boundedPolynomial (l : PolyLimits) (s : Env Polynomial) (op : Op) : Option Polynomial :=
  match op with
  | .mul a b => if (s a).length * (s b).length ≤ l.maxProducts then
      Polynomial.checked l (op.polynomial s) else none
  | _ => Polynomial.checked l (op.polynomial s)

theorem boundedPolynomial_sound (l : PolyLimits) (s : Env Polynomial) (op : Op) (q : Polynomial)
    (h : op.boundedPolynomial l s = some q) : op.polynomial s = q := by
  cases op <;> simp only [boundedPolynomial] at h
  all_goals first | exact Polynomial.checked_sound _ _ _ h | (split at h; exact Polynomial.checked_sound _ _ _ h; contradiction)

theorem polynomial_sound {R : Type} [Lean.Grind.CommRing R]
    (op : Op) (s : Env Polynomial) (x : Env R) :
    Polynomial.eval x (op.polynomial s) = op.eval (fun i => Polynomial.eval x (s i)) := by
  cases op <;> simp [polynomial,eval,Polynomial.eval_constant,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_neg,Expr.eval]

end Op

namespace PolyGraph

/-- The fallback is a formal variable, not a numerical zero. A valid program
never reads a missing register. -/
def read (a : Array Polynomial) : Env Polynomial := fun i => a.getD i (Polynomial.input i)

theorem read_push (a : Array Polynomial) (p : Polynomial) :
    read (a.push p) = write (read a) a.size p := by
  funext j
  simp only [read,Array.getD_eq_getD_getElem?,write]
  by_cases he : j = a.size
  · subst j; simp
  · simp [Array.getElem?_push,he]

def run (l : PolyLimits) : List Instr → Array Polynomial → Option (Array Polynomial)
  | [], a => some a
  | i :: rest, a => do
    if i.target != a.size then none else
      let p ← i.op.boundedPolynomial l (read a)
      run l rest (a.push p)

theorem run_sound {R : Type} [Lean.Grind.CommRing R] (l : PolyLimits)
    (p : List Instr) (a b : Array Polynomial) (x : Env R) (h : run l p a = some b) :
    (fun j => Polynomial.eval x (read b j)) =
      Program.eval p (fun j => Polynomial.eval x (read a j)) := by
  induction p generalizing a with
  | nil => simp [run] at h; subst b; rfl
  | cons i rest ih =>
    simp only [run] at h
    split at h
    · contradiction
    · rename_i ht
      have ht' : i.target = a.size := by simpa using ht
      cases hp : i.op.boundedPolynomial l (read a) with
      | none => simp [hp] at h
      | some q =>
        simp [hp] at h
        rw [ih (a.push q) h]
        simp only [Program.eval]
        congr 1
        funext j
        rw [read_push]
        have hq := Op.boundedPolynomial_sound l (read a) i.op q hp
        rw [← hq]
        by_cases hj : j = i.target
        · simp [Instr.eval,write,hj,ht',Op.polynomial_sound]
        · have hj' : j ≠ a.size := by simpa [ht'] using hj
          simp [Instr.eval,write,hj,hj']

def initial (n : Nat) : Array Polynomial := Array.ofFn (fun i : Fin n => Polynomial.input i.val)

theorem initial_sound {R : Type} [Lean.Grind.CommRing R] (n : Nat) (x : Env R) :
    (fun j => Polynomial.eval x (read (initial n) j)) = x := by
  funext j
  simp only [read,initial,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn]
  split <;> simp [Polynomial.eval_input]

def signature (l : PolyLimits) (g : Graph) : Option (List Polynomial) := do
  if !g.valid || g.registerCount > l.maxRegisters || g.outputs.size > l.maxRegisters ||
      l.maxTerms = 0 || l.maxDegree = 0 || l.maxCoefficientBits = 0 then none else
    let a ← run l g.instructions.toList (initial g.inputCount)
    some (g.outputs.toList.map (read a))

theorem signature_sound {R : Type} [Lean.Grind.CommRing R] (l : PolyLimits)
    (g : Graph) (s : List Polynomial) (x : Env R) (h : signature l g = some s) :
    s.map (Polynomial.eval x) = g.outputs.toList.map (Program.eval g.instructions.toList x) := by
  unfold signature at h
  split at h
  · contradiction
  · cases hr : run l g.instructions.toList (initial g.inputCount) with
    | none => simp [hr] at h
    | some a =>
      simp [hr] at h
      rw [← h,List.map_map]
      have he := run_sound l g.instructions.toList (initial g.inputCount) a x hr
      rw [initial_sound] at he
      exact congrArg (fun f => g.outputs.toList.map f) he

/-- Validate both shapes; output order and input numbering are part of the ABI. -/
def equivalent (l : PolyLimits) (a b : Graph) : Bool :=
  a.inputCount == b.inputCount &&
    match signature l a, signature l b with
    | some p, some q => decide (p = q)
    | _, _ => false

theorem equivalent_values {R : Type} [Lean.Grind.CommRing R] (l : PolyLimits)
    (a b : Graph) (x : Env R) (h : equivalent l a b = true) :
    a.outputs.toList.map (Program.eval a.instructions.toList x) =
      b.outputs.toList.map (Program.eval b.instructions.toList x) := by
  unfold equivalent at h
  have h := (Bool.and_eq_true_iff.mp h).2
  cases ha : signature l a <;> cases hb : signature l b <;> simp [ha,hb] at h
  rename_i p q
  subst q
  rw [← signature_sound l a p x ha,← signature_sound l b p x hb]

theorem equivalent_jets {R : Type} [Lean.Grind.CommRing R] (l : PolyLimits)
    (a b : Graph) (x v : Env R) (h : equivalent l a b = true) :
    a.expressions.map (Expr.jet x v) = b.expressions.map (Expr.jet x v) := by
  let d : Env (Dual R) := fun i => ⟨x i,v i⟩
  have he := equivalent_values l a b d h
  have ha := Program.eval_symbolic a.instructions.toList Expr.input d
  have hb := Program.eval_symbolic b.instructions.toList Expr.input d
  change (fun j => Expr.eval d (Program.symbolic a.instructions.toList Expr.input j)) = Program.eval a.instructions.toList d at ha
  change (fun j => Expr.eval d (Program.symbolic b.instructions.toList Expr.input j)) = Program.eval b.instructions.toList d at hb
  rw [← ha,← hb] at he
  have hmap := congrArg (List.map (fun (z : Dual R) => (z.primal,z.tangent))) he
  simpa [Graph.expressions,List.map_map,Function.comp_def,d,Dual.eval_jet] using hmap

end PolyGraph
end AxiomAD
