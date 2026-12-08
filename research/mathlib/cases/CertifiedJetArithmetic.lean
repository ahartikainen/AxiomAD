import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace AxiomADResearch.CertifiedJetArithmetic

/-- The exact value is a type index, not an input to a numerical radius
    formula. A certificate carries a reported value and a proved radius. -/
structure Ball (exact : ℝ) where
  center : ℝ
  radius : ℝ
  sound : |center - exact| ≤ radius

theorem radius_nonneg (a : Ball x) : 0 ≤ a.radius := (abs_nonneg _).trans a.sound

theorem magnitude_bound (a : Ball x) : |x| ≤ |a.center| + a.radius := by
  calc
    |x| = |a.center + -(a.center-x)| := by congr 1; ring
    _ ≤ |a.center| + |-(a.center-x)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg]; exact add_le_add_right a.sound _

noncomputable def point (x : ℝ) : Ball x := ⟨x,0,by simp⟩

/-- A local certificate is a bound at the reached operands. No global
    rounding oracle or exact-operand magnitude is required. -/
structure Local (target : ℝ) where
  result : ℝ
  error : ℝ
  sound : |result-target| ≤ error

noncomputable def exactLocal (x : ℝ) : Local x := ⟨x,0,by simp⟩

/-- Propagate a local rounded addition through uncertain operands. -/
noncomputable def add (a : Ball x) (b : Ball y) (r : Local (a.center+b.center)) : Ball (x+y) :=
  ⟨r.result, r.error + a.radius + b.radius, by
    calc
      _ ≤ |r.result-(a.center+b.center)| + |(a.center+b.center)-(x+y)| := abs_sub_le _ _ _
      _ ≤ r.error + (a.radius+b.radius) := by
        apply add_le_add r.sound
        rw [show a.center+b.center-(x+y)=(a.center-x)+(b.center-y) by ring]
        exact (abs_add_le _ _).trans (add_le_add a.sound b.sound)
      _ = _ := by ring⟩

/-- No unavailable exact magnitude enters the computed multiplication
    radius: |y| is bounded by |b.center|+b.radius. -/
noncomputable def mul (a : Ball x) (b : Ball y) (r : Local (a.center*b.center)) : Ball (x*y) :=
  ⟨r.result, r.error + |a.center| *b.radius + (|b.center|+b.radius)*a.radius, by
    have hb := magnitude_bound b
    have ha := radius_nonneg a
    calc
      _ ≤ |r.result-a.center*b.center| + |a.center*b.center-x*y| := abs_sub_le _ _ _
      _ ≤ r.error + (|a.center| *b.radius + (|b.center|+b.radius)*a.radius) := by
        apply add_le_add r.sound
        rw [show a.center*b.center-x*y = a.center*(b.center-y)+y*(a.center-x) by ring]
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left b.sound (abs_nonneg _))
          ((mul_le_mul_of_nonneg_left a.sound (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right hb ha))
      _ = _ := by ring⟩

noncomputable def neg (a : Ball x) (r : Local (-a.center)) : Ball (-x) :=
  ⟨r.result, r.error+a.radius, by
    calc
      _ ≤ |r.result-(-a.center)| + |-a.center-(-x)| := abs_sub_le _ _ _
      _ ≤ _ := by
        apply add_le_add r.sound
        rw [show -a.center-(-x) = -(a.center-x) by ring, abs_neg]
        exact a.sound⟩

/-- FMA uses a single local rounding certificate, not a rounded multiply
    followed by a rounded addition. -/
noncomputable def fma (a : Ball x) (b : Ball y) (c : Ball z)
    (r : Local (a.center*b.center+c.center)) : Ball (x*y+z) :=
  add (mul a b (exactLocal (a.center*b.center))) c r

theorem add_bound (a : Ball x) (b : Ball y) (r : Local (a.center+b.center)) :
    |r.result-(x+y)| ≤ r.error+a.radius+b.radius := (add a b r).sound

theorem mul_bound (a : Ball x) (b : Ball y) (r : Local (a.center*b.center)) :
    |r.result-x*y| ≤ r.error+|a.center| *b.radius+(|b.center|+b.radius)*a.radius := (mul a b r).sound

theorem fma_bound (a : Ball x) (b : Ball y) (c : Ball z)
    (r : Local (a.center*b.center+c.center)) :
    |r.result-(x*y+z)| ≤ r.error+|a.center| *b.radius+(|b.center|+b.radius)*a.radius+c.radius := by
  have h := (fma a b c r).sound
  change |r.result-(x*y+z)| ≤ r.error + (0+|a.center| *b.radius+(|b.center|+b.radius)*a.radius)+c.radius at h
  simpa only [zero_add, add_assoc] using h

/-- A provider has to produce a local proof for each reached operation.
    It may be exact reference evaluation, a checked trace, or an IEEE model.
    This interface is not a claim that arbitrary machine results are finite. -/
structure Arithmetic where
  plus : (x y : ℝ) → Local (x+y)
  times : (x y : ℝ) → Local (x*y)
  negative : (x : ℝ) → Local (-x)

noncomputable def cadd (op : Arithmetic) (a : Ball x) (b : Ball y) : Ball (x+y) :=
  add a b (op.plus a.center b.center)
noncomputable def cmul (op : Arithmetic) (a : Ball x) (b : Ball y) : Ball (x*y) :=
  mul a b (op.times a.center b.center)
noncomputable def cneg (op : Arithmetic) (a : Ball x) : Ball (-x) := neg a (op.negative a.center)

/-- A mixed jet has independent enclosures for each component, including
    both first directional derivatives and the mixed second derivative. -/
structure Jet where
  v : ℝ
  d : ℝ
  u : ℝ
  m : ℝ

noncomputable def Jet.add (a b : Jet) : Jet := ⟨a.v+b.v,a.d+b.d,a.u+b.u,a.m+b.m⟩
noncomputable def Jet.mul (a b : Jet) : Jet :=
  ⟨a.v*b.v,a.d*b.v+a.v*b.d,a.u*b.v+a.v*b.u,
    ((a.m*b.v+a.d*b.u)+a.u*b.d)+a.v*b.m⟩
noncomputable def Jet.neg (a : Jet) : Jet := ⟨-a.v,-a.d,-a.u,-a.m⟩

structure Enclosure (j : Jet) where
  v : Ball j.v
  d : Ball j.d
  u : Ball j.u
  m : Ball j.m

noncomputable def exactJet (j : Jet) : Enclosure j := ⟨point j.v,point j.d,point j.u,point j.m⟩

noncomputable def jetAdd (op : Arithmetic) (a : Enclosure x) (b : Enclosure y) : Enclosure (x.add y) :=
  ⟨cadd op a.v b.v,cadd op a.d b.d,cadd op a.u b.u,cadd op a.m b.m⟩

/-- Ordered mixed-mode product rule. Each term and every accumulation uses
    the same local certificate interface. -/
noncomputable def jetMul (op : Arithmetic) (a : Enclosure x) (b : Enclosure y) : Enclosure (x.mul y) :=
  ⟨cmul op a.v b.v,
   cadd op (cmul op a.d b.v) (cmul op a.v b.d),
   cadd op (cmul op a.u b.v) (cmul op a.v b.u),
   cadd op (cadd op (cadd op (cmul op a.m b.v) (cmul op a.d b.u)) (cmul op a.u b.d)) (cmul op a.v b.m)⟩

noncomputable def jetNeg (op : Arithmetic) (a : Enclosure x) : Enclosure x.neg :=
  ⟨cneg op a.v,cneg op a.d,cneg op a.u,cneg op a.m⟩

inductive Expr (n : Nat) where
  | input : Fin n → Expr n
  | add : Expr n → Expr n → Expr n
  | mul : Expr n → Expr n → Expr n
  | neg : Expr n → Expr n

noncomputable def eval (inputs : Fin n → Jet) : Expr n → Jet
  | .input i => inputs i
  | .add a b => (eval inputs a).add (eval inputs b)
  | .mul a b => (eval inputs a).mul (eval inputs b)
  | .neg a => (eval inputs a).neg

/-- End-to-end certificate construction for a polynomial mixed-jet
    expression, with approximate inputs. The dependent return type ensures
    that every radius encloses the *exact* expression component. -/
noncomputable def evaluate (op : Arithmetic) (inputs : Fin n → Jet)
    (reported : ∀ i, Enclosure (inputs i)) : (e : Expr n) → Enclosure (eval inputs e)
  | .input i => reported i
  | .add a b => jetAdd op (evaluate op inputs reported a) (evaluate op inputs reported b)
  | .mul a b => jetMul op (evaluate op inputs reported a) (evaluate op inputs reported b)
  | .neg a => jetNeg op (evaluate op inputs reported a)

def Enclosed (a : Enclosure j) : Prop :=
  |a.v.center-j.v| ≤ a.v.radius ∧ |a.d.center-j.d| ≤ a.d.radius ∧
  |a.u.center-j.u| ≤ a.u.radius ∧ |a.m.center-j.m| ≤ a.m.radius

theorem jet_enclosed (a : Enclosure j) : Enclosed a := ⟨a.v.sound,a.d.sound,a.u.sound,a.m.sound⟩

theorem evaluation_sound (op : Arithmetic) (inputs : Fin n → Jet)
    (reported : ∀ i, Enclosure (inputs i)) (e : Expr n) :
    Enclosed (evaluate op inputs reported e) := jet_enclosed _

/-- A reverse accumulation and its tangent share the same algebraic
    operations. This is a local VJP/HVP contract, including an old adjoint. -/
noncomputable def reverseUpdate (op : Arithmetic) (old : Ball z) (w : Ball x) (slope : Ball y) : Ball (z+x*y) :=
  cadd op old (cmul op w slope)

noncomputable def reverseTangent (op : Arithmetic) (old : Ball dz) (w : Ball x) (dw : Ball dx)
    (slope : Ball y) (dslope : Ball dy) : Ball (dz+(dx*y+x*dy)) :=
  cadd op old (cadd op (cmul op dw slope) (cmul op w dslope))

theorem reverse_update_sound (op : Arithmetic) (old : Ball z) (w : Ball x) (slope : Ball y) :
    |(reverseUpdate op old w slope).center-(z+x*y)| ≤ (reverseUpdate op old w slope).radius :=
  (reverseUpdate op old w slope).sound

theorem reverse_tangent_sound (op : Arithmetic) (old : Ball dz) (w : Ball x) (dw : Ball dx)
    (slope : Ball y) (dslope : Ball dy) :
    |(reverseTangent op old w dw slope dslope).center-(dz+(dx*y+x*dy))| ≤
      (reverseTangent op old w dw slope dslope).radius := (reverseTangent op old w dw slope dslope).sound

end AxiomADResearch.CertifiedJetArithmetic
