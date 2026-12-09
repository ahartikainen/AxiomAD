import LogGammaCertificate
import TrigRangeCertificates

namespace AxiomADResearch.DensityExpressionReference
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates
open SignedIntervalCertificates GammaDerivativeCertificates LogGammaCertificate TrigRangeCertificates

/-! Independent exact-rational reference for scalar density expressions. The
    evaluator may reject a domain or a finite precision budget. It never uses
    native floating point or trusts a reported special-function value. -/
inductive Expr where
  | var : Nat → Expr
  | rat : ℚ → Expr
  | pi : Expr
  | add : Expr → Expr → Expr
  | neg : Expr → Expr
  | mul : Expr → Expr → Expr
  | inv : Expr → Expr
  | log : Expr → Expr
  | exp : Expr → Expr
  | lgamma : Expr → Expr
  | psi : Expr → Expr
  | trigamma : Expr → Expr
  deriving Repr

instance : Add Expr := ⟨Expr.add⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : Sub Expr := ⟨fun a b => .add a (.neg b)⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Div Expr := ⟨fun a b => .mul a (.inv b)⟩
instance : OfNat Expr n := ⟨.rat n⟩

def square (a : Expr) : Expr := a*a

noncomputable def denote (env : Nat → ℝ) : Expr → ℝ
  | .var i => env i
  | .rat r => r
  | .pi => Real.pi
  | .add a b => denote env a + denote env b
  | .neg a => -denote env a
  | .mul a b => denote env a * denote env b
  | .inv a => (denote env a)⁻¹
  | .log a => Real.log (denote env a)
  | .exp a => Real.exp (denote env a)
  | .lgamma a => lgamma (denote env a)
  | .psi a => psi (denote env a)
  | .trigamma a => trigamma (denote env a)

/-- The order controls elementary series and the depth controls gamma tails.
    They are independent: increasing depth need not refine elementary error. -/
structure Budget where
  order : Nat
  depth : Nat
  deriving Repr

def point (q : ℚ) : Bounds := ⟨q,q⟩

/-- Positive gamma providers accept exact rational arguments only. This is
    sufficient for shape parameters and sums of shapes in our densities. -/
def atPoint (f : ℚ → Option Bounds) (a : Bounds) : Option Bounds :=
  if a.lo = a.hi then f a.lo else none

theorem point_sound (q : ℚ) : (point q).encloses (q : ℝ) := ⟨le_rfl,le_rfl⟩

theorem at_point_sound (f : ℚ → Option Bounds) (g : ℝ → ℝ)
    (hf : ∀ q b, f q = some b → b.encloses (g (q : ℝ)))
    (a b : Bounds) (x : ℝ) (ha : a.encloses x) (h : atPoint f a = some b) :
    b.encloses (g x) := by
  unfold atPoint at h
  split at h
  next he =>
    have hx : x = (a.lo : ℝ) := le_antisymm (by simpa only [← he] using ha.2) ha.1
    rw [hx]
    exact hf _ _ h
  next _ => contradiction

def evaluate (env : Nat → ℚ) (p : Budget) : Expr → Option Bounds
  | .var i => some (point (env i))
  | .rat r => some (point r)
  | .pi => some (piBounds p.order)
  | .add a b => do pure (add (← evaluate env p a) (← evaluate env p b))
  | .neg a => (evaluate env p a).map neg
  | .mul a b => do pure (product (← evaluate env p a) (← evaluate env p b))
  | .inv a => (evaluate env p a).bind reciprocal
  | .log a => (evaluate env p a).bind (fun v => logInterval v p.order)
  | .exp a => (evaluate env p a).bind (fun v => expInterval v p.order)
  | .lgamma a => (evaluate env p a).bind (atPoint (fun q => lgammaFull q p.depth p.order))
  | .psi a => (evaluate env p a).bind (atPoint (fun q => psiFull q p.depth p.order))
  | .trigamma a => (evaluate env p a).bind (atPoint (fun q => trigammaFull q p.depth))

/-- Lifting a partial unary enclosure operator through option-valued evaluation. -/
theorem bind_sound (o : Option Bounds) (f : Bounds → Option Bounds) (g : ℝ → ℝ)
    (x : ℝ) (b : Bounds) (ho : ∀ a, o = some a → a.encloses x)
    (hf : ∀ a c, a.encloses x → f a = some c → c.encloses (g x))
    (h : o.bind f = some b) : b.encloses (g x) := by
  cases ha : o <;> simp [ha] at h
  next a => exact hf a b (ho a ha) h

/-- All reported interval endpoints come from the executable evaluator. -/
theorem evaluate_sound (env : Nat → ℚ) (p : Budget) (e : Expr) (out : Bounds)
    (h : evaluate env p e = some out) : out.encloses (denote (fun i => (env i : ℝ)) e) := by
  induction e generalizing out with
  | var i =>
    simp [evaluate] at h
    subst out
    exact point_sound _
  | rat q =>
    simp [evaluate] at h
    subst out
    exact point_sound _
  | pi =>
    simp [evaluate] at h
    subst out
    exact pi_bounds_sound _
  | add a b ia ib =>
    simp only [evaluate] at h
    cases ha : evaluate env p a <;> simp [ha] at h
    next va =>
      cases hb : evaluate env p b <;> simp [hb] at h
      next vb =>
        subst out
        exact add_sound _ _ _ _ (ia _ ha) (ib _ hb)
  | mul a b ia ib =>
    simp only [evaluate] at h
    cases ha : evaluate env p a <;> simp [ha] at h
    next va =>
      cases hb : evaluate env p b <;> simp [hb] at h
      next vb =>
        subst out
        exact product_sound _ _ _ _ (ia _ ha) (ib _ hb)
  | neg a ia =>
    simp only [evaluate] at h
    cases ha : evaluate env p a <;> simp [ha] at h
    next va =>
      subst out
      exact neg_sound _ _ (ia _ ha)
  | inv a ia =>
    exact bind_sound _ _ (fun x => x⁻¹) _ _ ia
      (fun v b hv hb => by simpa only [one_div] using (reciprocal_sound v b _ hv hb).2) h
  | log a ia =>
    exact bind_sound _ _ Real.log _ _ ia
      (fun v b hv hb => log_interval_sound v b _ p.order hv hb) h
  | exp a ia =>
    exact bind_sound _ _ Real.exp _ _ ia
      (fun v b hv hb => exp_interval_sound v b _ p.order hv hb) h
  | lgamma a ia =>
    exact bind_sound _ _ lgamma _ _ ia
      (fun v b hv hb => at_point_sound _ _ (fun q c hc => (lgamma_full_sound q p.depth p.order c hc).2) v b _ hv hb) h
  | psi a ia =>
    exact bind_sound _ _ psi _ _ ia
      (fun v b hv hb => at_point_sound _ _ (fun q c hc => (psi_full_sound q p.depth p.order c hc).2) v b _ hv hb) h
  | trigamma a ia =>
    exact bind_sound _ _ trigamma _ _ ia
      (fun v b hv hb => at_point_sound _ _ (fun q c hc => (trigamma_full_sound q p.depth c hc).2) v b _ hv hb) h

/-- Validity for differentiating once, deliberately excluding third and
    higher gamma derivatives. A second derivative is obtained by applying
    the theorem to the first derivative expression. -/
def DifferentiableExpr (env : Nat → ℝ) : Expr → Prop
  | .var _ | .rat _ | .pi => True
  | .add a b | .mul a b => DifferentiableExpr env a ∧ DifferentiableExpr env b
  | .neg a | .exp a => DifferentiableExpr env a
  | .inv a => DifferentiableExpr env a ∧ denote env a ≠ 0
  | .log a | .lgamma a | .psi a => DifferentiableExpr env a ∧ 0 < denote env a
  | .trigamma _ => False

/-- Symbolic directional differentiation with rational seed components.
    The trigamma branch is intentionally unavailable for differentiation:
    `DifferentiableExpr` excludes it. -/
def diff (d : Nat → ℚ) : Expr → Expr
  | .var i => .rat (d i)
  | .rat _ | .pi => 0
  | .add a b => diff d a + diff d b
  | .neg a => -(diff d a)
  | .mul a b => diff d a*b+a*diff d b
  | .inv a => -(diff d a)/(a*a)
  | .log a => diff d a/a
  | .exp a => .exp a*diff d a
  | .lgamma a => .psi a*diff d a
  | .psi a => .trigamma a*diff d a
  | .trigamma _ => 0

/-- Actual symbolic differentiation is correct for arbitrary differentiable
    input curves with the supplied first derivative at the evaluation point. -/
theorem diff_sound (env : ℝ → Nat → ℝ) (d : Nat → ℚ) (t : ℝ) (e : Expr)
    (hvar : ∀ i, HasDerivAt (fun z => env z i) (d i : ℝ) t)
    (hv : DifferentiableExpr (env t) e) :
    HasDerivAt (fun z => denote (env z) e) (denote (env t) (diff d e)) t := by
  induction e with
  | var i => exact hvar i
  | rat q => exact hasDerivAt_const _ _
  | pi => exact hasDerivAt_const _ _
  | add a b ia ib => exact (ia hv.1).add (ib hv.2)
  | neg a ia => exact (ia hv).neg
  | mul a b ia ib => exact (ia hv.1).mul (ib hv.2)
  | inv a ia =>
    change HasDerivAt (fun z => (denote (env z) a)⁻¹)
      (-(denote (env t) (diff d a)) * (denote (env t) a * denote (env t) a)⁻¹) t
    have hh := (hasDerivAt_inv hv.2).comp t (ia hv.1)
    convert hh using 1
    · rfl
    · rw [pow_two]; ring
  | log a ia =>
    change HasDerivAt (fun z => Real.log (denote (env z) a))
      (denote (env t) (diff d a) * (denote (env t) a)⁻¹) t
    simpa only [div_eq_mul_inv] using (ia hv.1).log hv.2.ne'
  | exp a ia =>
    simpa [diff,denote, HMul.hMul, Mul.mul, mul_comm] using (ia hv).exp
  | lgamma a ia =>
    exact ((lgamma_differentiable _ hv.2).hasDerivAt.comp t (ia hv.1))
  | psi a ia => exact (trigamma_derivative _ hv.2).comp t (ia hv.1)
  | trigamma a ia => exact False.elim hv

/-- The density expressions contain no pre-differentiated gamma functions. -/
def SupportsTwo : Expr → Prop
  | .var _ | .rat _ | .pi => True
  | .add a b | .mul a b => SupportsTwo a ∧ SupportsTwo b
  | .neg a | .inv a | .log a | .exp a | .lgamma a => SupportsTwo a
  | .psi _ | .trigamma _ => False

theorem diff_valid (env : Nat → ℝ) (d : Nat → ℚ) (e : Expr)
    (hv : DifferentiableExpr env e) (ht : SupportsTwo e) :
    DifferentiableExpr env (diff d e) := by
  induction e with
  | var i => trivial
  | rat q => trivial
  | pi => trivial
  | add a b ia ib => exact ⟨ia hv.1 ht.1,ib hv.2 ht.2⟩
  | neg a ia => exact ia hv ht
  | mul a b ia ib => exact ⟨⟨ia hv.1 ht.1,hv.2⟩,⟨hv.1,ib hv.2 ht.2⟩⟩
  | inv a ia =>
    exact ⟨ia hv.1 ht,⟨⟨hv.1,hv.1⟩,mul_ne_zero hv.2 hv.2⟩⟩
  | log a ia => exact ⟨ia hv.1 ht,⟨hv.1,hv.2.ne'⟩⟩
  | exp a ia => exact ⟨hv,ia hv ht⟩
  | lgamma a ia => exact ⟨hv,ia hv.1 ht⟩
  | psi a ia => exact False.elim ht
  | trigamma a ia => exact False.elim ht

/-- The second symbolic expression differentiates the first in the second
    direction, not a derivative of a rounded approximation. -/
theorem mixed_diff_sound (env : ℝ → Nat → ℝ) (d v : Nat → ℚ) (t : ℝ) (e : Expr)
    (hvar : ∀ i, HasDerivAt (fun z => env z i) (v i : ℝ) t)
    (hv : DifferentiableExpr (env t) e) (ht : SupportsTwo e) :
    HasDerivAt (fun z => denote (env z) (diff d e)) (denote (env t) (diff v (diff d e))) t :=
  diff_sound env v t _ hvar (diff_valid _ _ _ hv ht)

/-- Enclose the value and two symbolic derivative expressions. The
    derivative interpretation requires `DifferentiableExpr` and `SupportsTwo`
    as in `diff_sound` and `mixed_diff_sound`. ScalarDensityReference proves
    those conditions for its admitted inputs. -/
structure JetBounds where
  value : Bounds
  first : Bounds
  mixed : Bounds
  deriving Repr

def referenceJet (env d v : Nat → ℚ) (p : Budget) (e : Expr) : Option JetBounds := do
  let first := diff d e
  pure ⟨← evaluate env p e, ← evaluate env p first, ← evaluate env p (diff v first)⟩

theorem reference_jet_sound (env d v : Nat → ℚ) (p : Budget) (e : Expr) (b : JetBounds)
    (h : referenceJet env d v p e = some b) :
    b.value.encloses (denote (fun i => (env i : ℝ)) e) ∧
    b.first.encloses (denote (fun i => (env i : ℝ)) (diff d e)) ∧
    b.mixed.encloses (denote (fun i => (env i : ℝ)) (diff v (diff d e))) := by
  unfold referenceJet at h
  dsimp only at h
  cases ha : evaluate env p e <;> simp [ha] at h
  next a =>
    cases hb : evaluate env p (diff d e) <;> simp [hb] at h
    next c =>
      cases hc : evaluate env p (diff v (diff d e)) <;> simp [hc] at h
      next m =>
        subst b
        exact ⟨evaluate_sound _ _ _ _ ha,evaluate_sound _ _ _ _ hb,evaluate_sound _ _ _ _ hc⟩

end AxiomADResearch.DensityExpressionReference
