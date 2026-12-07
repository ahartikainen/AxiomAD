import SecondOrderOperator
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace AxiomADResearch.CompilerScalar

open OperatorJet (Jet Curve Valid)

/-- The non-polynomial operations are explicit IR nodes, not hidden in
arbitrary callbacks. The acceptance policy is part of the checked API. -/
inductive Unary where
  | neg | square | exp | log | inv
  deriving DecidableEq, BEq, Repr

/-- Exact scalar interpretation. Unsupported operations must be rejected by
`accept`; the total interpretation is only used in mathematical proofs.
This record does not claim that arbitrary numerical functions implement exp/log. -/
structure Laws (K : Type) where
  exp : K → K
  log : K → K
  positive : K → Bool
  nonzero : K → Bool
  hasExp : Bool
  hasLog : Bool

variable {K : Type} [Field K]

def accept (l : Laws K) (u : Unary) (a : K) : Bool :=
  match u with
  | .neg | .square => true
  | .exp => l.hasExp
  | .log => l.hasLog && l.positive a
  | .inv => l.nonzero a

def value (l : Laws K) (u : Unary) (a : K) : K :=
  match u with
  | .neg => -a
  | .square => a*a
  | .exp => l.exp a
  | .log => l.log a
  | .inv => a⁻¹

def slope (l : Laws K) (u : Unary) (a : K) : K :=
  match u with
  | .neg => -1
  | .square => 2*a
  | .exp => l.exp a
  | .log => a⁻¹
  | .inv => -(a⁻¹*a⁻¹)

def curvature (l : Laws K) (u : Unary) (a : K) : K :=
  match u with
  | .neg => 0
  | .square => 2
  | .exp => l.exp a
  | .log => -(a⁻¹*a⁻¹)
  | .inv => 2*(a⁻¹*a⁻¹*a⁻¹)

def jet (l : Laws K) (u : Unary) (a : Jet K) : Jet K :=
  ⟨value l u a.value, slope l u a.value * a.first,
   curvature l u a.value * a.first*a.first + slope l u a.value*a.second⟩

@[simp] theorem jet_value (l : Laws K) (u : Unary) (a : Jet K) :
    (jet l u a).value = value l u a.value := rfl

/-- The transpose of the local first-order linearization. -/
def pull (l : Laws K) (u : Unary) (a w : K) : K := w*slope l u a

theorem pull_pair (l : Laws K) (u : Unary) (a : Jet K) (w : K) :
    w*(jet l u a).first = pull l u a.value w * a.first := by
  simp only [jet,pull]; ring

/-- Mixed forward/reverse rule: differentiate a cotangent multiplication.
The seed's derivative is kept; it need not be a constant at intermediate nodes. -/
def pullTangent (l : Laws K) (u : Unary) (a w : Jet K) : K :=
  w.first*slope l u a.value + w.value*curvature l u a.value*a.first

theorem second_pair (l : Laws K) (u : Unary) (a w : Jet K) :
    w.first*(jet l u a).first + w.value*(jet l u a).second =
      pullTangent l u a w*a.first + pull l u a.value w.value*a.second := by
  simp only [jet,pullTangent,pull]; ring

/-- Rational tests can execute the field fragment, but not transcendental
operations. The disabled placeholders are never accepted by the checked API. -/
def rational : Laws ℚ := ⟨fun _ => 0,fun _ => 0,(fun x => decide (0 < x)),
  (fun x => decide (x ≠ 0)),false,false⟩

noncomputable def real : Laws Real := by
  classical
  exact ⟨Real.exp,Real.log,(fun x => decide (0 < x)),(fun x => decide (x ≠ 0)),true,true⟩

theorem real_domain (u : Unary) (a : Real) : accept real u a = true ↔
    match u with
    | .log => 0 < a
    | .inv => a ≠ 0
    | _ => True := by
  classical
  cases u <;> simp [accept,real]

/-- The scalar value/slope/curvature used by the interpreter have classical
real derivatives on their explicit domains. -/
theorem value_derivative (u : Unary) (f : Real → Real) (df t : Real)
    (h : HasDerivAt f df t) (hd : accept real u (f t) = true) :
    HasDerivAt (fun s => value real u (f s)) (slope real u (f t)*df) t := by
  have hd := (real_domain u (f t)).mp hd
  cases u with
  | neg => simpa [value,slope] using h.fun_neg
  | square =>
    convert h.fun_mul h using 1
    · rfl
    · simp [slope]; ring
  | exp => simpa [value,slope,real,mul_comm] using h.exp
  | log => simpa [value,slope,real,div_eq_mul_inv,mul_comm] using h.log (ne_of_gt hd)
  | inv =>
    convert h.fun_inv hd using 1
    · rfl
    · simp [slope,div_eq_mul_inv,pow_two,mul_inv_rev]; ring

theorem slope_derivative (u : Unary) (f : Real → Real) (df t : Real)
    (h : HasDerivAt f df t) (hd : accept real u (f t) = true) :
    HasDerivAt (fun s => slope real u (f s)) (curvature real u (f t)*df) t := by
  have hd := (real_domain u (f t)).mp hd
  cases u with
  | neg => simpa [slope,curvature] using hasDerivAt_const t (-1 : Real)
  | square => simpa [slope,curvature] using h.const_mul 2
  | exp => simpa [slope,curvature,real,mul_comm] using h.exp
  | log =>
    convert h.fun_inv (ne_of_gt hd) using 1
    · rfl
    · simp [curvature,div_eq_mul_inv,pow_two,mul_inv_rev]; ring
  | inv =>
    have hi := h.fun_inv hd
    convert (hi.fun_mul hi).fun_neg using 1
    · rfl
    · simp [curvature,div_eq_mul_inv,pow_two,mul_inv_rev]; ring

/-- Validity for an entire curve is used for the second-derivative theorem.
At a point the first derivative needs only the local domain condition. -/
theorem curve_valid (u : Unary) (a : Curve) (ha : Valid a)
    (hd : ∀ t, accept real u (a t).value = true) :
    Valid (fun t => jet real u (a t)) := by
  intro t
  constructor
  · exact value_derivative u _ _ _ (ha t).1 (hd t)
  · have hs := slope_derivative u (fun s => (a s).value) (a t).first t (ha t).1 (hd t)
    convert hs.fun_mul (ha t).2 using 1
    · rfl
    · simp only [jet]

theorem classical_pull_tangent (u : Unary) (a w : Curve) (ha : Valid a) (hw : Valid w)
    (hd : accept real u (a t).value = true) :
    HasDerivAt (fun s => pull real u (a s).value (w s).value)
      (pullTangent real u (a t) (w t)) t := by
  have hs := slope_derivative u (fun s => (a s).value) (a t).first t (ha t).1 hd
  convert (hw t).1.fun_mul hs using 1
  · rfl
  · simp only [pullTangent]; ring

#eval do
  let a : Jet ℚ := ⟨2,3,5⟩
  let q := jet rational .inv a
  unless q.value == 1/2 && q.first == -3/4 && q.second == 1 do
    throw (IO.userError "reciprocal second jet")
  unless !(accept rational .log 2) && !(accept rational .exp 2) &&
      !(accept rational .inv 0) && accept rational .inv (-2) do
    throw (IO.userError "scalar domain policy")
  IO.println "PASS checked scalar law fixtures"

end AxiomADResearch.CompilerScalar
