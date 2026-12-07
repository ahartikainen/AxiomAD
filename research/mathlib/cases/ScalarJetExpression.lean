import ScalarJetPrimitives

namespace AxiomADResearch.ScalarJetExpression
open ScalarJetAlgebra ScalarJetPrimitives BinaryRangeReduction StableRangeCertificates
open Real

/-- Independent precision budgets: series length and sqrt subdivision count.
    These control certificate work, not the numerical function's definition. -/
structure Budget where
  series : ℕ
  piTerms : ℕ
  sqrtSteps : ℕ

inductive Unary where
  | inv | exp | log | sqrt | sin | cos | atan
  deriving Repr, DecidableEq

noncomputable def Unary.denote : Unary → ℝ → ℝ
  | .inv => fun x => x⁻¹
  | .exp => Real.exp
  | .log => Real.log
  | .sqrt => Real.sqrt
  | .sin => Real.sin
  | .cos => Real.cos
  | .atan => Real.arctan

def Unary.certify (p : Budget) (a : Bounds) : Unary → Option (ScalarJet Bounds)
  | .inv => reciprocalJet a
  | .exp => expJet a p.series
  | .log => logJet a p.series
  | .sqrt => sqrtJet a p.sqrtSteps
  | .sin => sinJet a p.piTerms p.series
  | .cos => cosJet a p.piTerms p.series
  | .atan => atanJet a p.series p.piTerms

/-- An accepted local rule certifies actual derivatives, including the
    local differentiability needed for composition of second derivatives. -/
theorem unary_sound (op : Unary) (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : op.certify p a = some b) :
    ∃ j, IsJet op.denote x j ∧ b.encloses j := by
  cases op with
  | inv =>
    obtain ⟨hx,hj⟩ := reciprocal_jet_sound _ _ _ ha h
    exact ⟨reciprocalExact x,reciprocal_jet x hx,hj⟩
  | exp => exact ⟨expExact x,exp_jet x,exp_jet_sound _ _ _ _ ha h⟩
  | log =>
    obtain ⟨hx,hj⟩ := log_jet_sound _ _ _ _ ha h
    exact ⟨logExact x,log_jet x hx,hj⟩
  | sqrt =>
    obtain ⟨hx,hj⟩ := sqrt_jet_sound _ _ _ _ ha h
    exact ⟨sqrtExact x,sqrt_jet x hx,hj⟩
  | sin => exact ⟨sinExact x,sin_jet x,sin_jet_sound _ _ _ _ _ ha h⟩
  | cos => exact ⟨cosExact x,cos_jet x,cos_jet_sound _ _ _ _ _ ha h⟩
  | atan => exact ⟨atanExact x,atan_jet x,atan_jet_sound _ _ _ _ _ ha h⟩

/-- Reference expression trees over an explicitly bounded input arity.
    A leaf can be a value, a constant or an arbitrary twice differentiable
    input curve; no assumption of independence between leaves is needed. -/
inductive Expr (n : ℕ) where
  | arg (i : Fin n)
  | lit (q : ℚ)
  | plus (a b : Expr n)
  | times (a b : Expr n)
  | negative (a : Expr n)
  | sq (a : Expr n)
  | unary (op : Unary) (a : Expr n)
  deriving Repr

noncomputable def Expr.denote {n : ℕ} (f : Fin n → ℝ → ℝ) : Expr n → ℝ → ℝ
  | .arg i => f i
  | .lit q => fun _ => q
  | .plus a b => fun t => a.denote f t+b.denote f t
  | .times a b => fun t => a.denote f t*b.denote f t
  | .negative a => fun t => -a.denote f t
  | .sq a => fun t => (a.denote f t)^2
  | .unary op a => fun t => op.denote (a.denote f t)

def Expr.certify {n : ℕ} (p : Budget) (args : Fin n → ScalarJet Bounds) : Expr n → Option (ScalarJet Bounds)
  | .arg i => some (args i)
  | .lit q => some (constantBounds (point q))
  | .plus a b => do pure (addBounds (← a.certify p args) (← b.certify p args))
  | .times a b => do pure (mulBounds (← a.certify p args) (← b.certify p args))
  | .negative a => do pure (negBounds (← a.certify p args))
  | .sq a => do pure (squareJetBounds (← a.certify p args))
  | .unary op a => do
    let b ← a.certify p args
    let c ← op.certify p b.value
    pure (compBounds c b)

/-- All compositions of the covered operations preserve the full
    value/first/second derivative enclosure whenever the checker accepts.
    This includes repeated and correlated operands and non-affine curves. -/
theorem expression_sound {n : ℕ} (e : Expr n) (p : Budget) (f : Fin n → ℝ → ℝ)
    (x : ℝ) (j : Fin n → ScalarJet ℝ) (args : Fin n → ScalarJet Bounds)
    (hj : ∀ i, IsJet (f i) x (j i)) (hb : ∀ i, (args i).encloses (j i))
    (b : ScalarJet Bounds) (h : e.certify p args = some b) :
    ∃ v, IsJet (e.denote f) x v ∧ b.encloses v := by
  induction e generalizing b with
  | arg i =>
    simp only [Expr.certify,Option.some.injEq] at h
    subst b
    exact ⟨j i,hj i,hb i⟩
  | lit q =>
    simp only [Expr.certify,Option.some.injEq] at h
    subst b
    exact ⟨constantExact (q:ℝ),constant_jet _ _,constant_bounds_sound _ _ (point_sound q)⟩
  | plus a c ia ic =>
    simp only [Expr.certify] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨u,hu,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨v,hv,h⟩
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    obtain ⟨ju,hju,eu⟩ := ia u hu
    obtain ⟨jv,hjv,ev⟩ := ic v hv
    exact ⟨addExact ju jv,add_jet hju hjv,add_bounds_sound eu ev⟩
  | times a c ia ic =>
    simp only [Expr.certify] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨u,hu,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨v,hv,h⟩
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    obtain ⟨ju,hju,eu⟩ := ia u hu
    obtain ⟨jv,hjv,ev⟩ := ic v hv
    exact ⟨mulExact ju jv,mul_jet hju hjv,mul_bounds_sound eu ev⟩
  | negative a ia =>
    simp only [Expr.certify] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨u,hu,h⟩
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    obtain ⟨ju,hju,eu⟩ := ia u hu
    exact ⟨negExact ju,neg_jet hju,neg_bounds_sound eu⟩
  | sq a ia =>
    simp only [Expr.certify] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨u,hu,h⟩
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    obtain ⟨ju,hju,eu⟩ := ia u hu
    exact ⟨squareExact ju,square_jet hju,square_jet_bounds_sound eu⟩
  | unary op a ia =>
    simp only [Expr.certify] at h
    rcases Option.bind_eq_some_iff.mp h with ⟨u,hu,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨v,hv,h⟩
    simp only [Option.pure_def,Option.some.injEq] at h
    subst b
    obtain ⟨ju,hju,eu⟩ := ia u hu
    have he : u.value.encloses (a.denote f x) := hju.value_eq ▸ eu.1
    obtain ⟨jv,hjv,ev⟩ := unary_sound op p _ _ _ he hv
    exact ⟨compExact jv ju,comp_jet (f := op.denote) (g := a.denote f) hjv hju,comp_bounds_sound ev eu⟩

/-- Numerical results can be consumed without the existential jet witness. -/
theorem expression_encloses_derivatives {n : ℕ} (e : Expr n) (p : Budget) (f : Fin n → ℝ → ℝ)
    (x : ℝ) (j : Fin n → ScalarJet ℝ) (args : Fin n → ScalarJet Bounds)
    (hj : ∀ i, IsJet (f i) x (j i)) (hb : ∀ i, (args i).encloses (j i))
    (b : ScalarJet Bounds) (h : e.certify p args = some b) :
    b.value.encloses (e.denote f x) ∧ b.first.encloses (deriv (e.denote f) x) ∧
      b.second.encloses (deriv (deriv (e.denote f)) x) := by
  obtain ⟨v,hv,he⟩ := expression_sound e p f x j args hj hb b h
  exact ⟨hv.value_eq ▸ he.1,hv.first_deriv.deriv.symm ▸ he.2.1,hv.second_deriv.deriv.symm ▸ he.2.2⟩

/-- The ordinary univariate derivative is a particular instance of the
    arbitrary-curve certificate, even at an uncertain input point. -/
def certifyScalar (e : Expr 1) (p : Budget) (a : Bounds) : Option (ScalarJet Bounds) :=
  e.certify p (fun _ => inputBounds a)

theorem certify_scalar_sound (e : Expr 1) (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar e p a = some b) :
    ∃ j, IsJet (e.denote (fun _ => id)) x j ∧ b.encloses j :=
  expression_sound e p (fun _ => id) x (fun _ => inputExact x) (fun _ => inputBounds a)
    (fun _ => input_jet x) (fun _ => input_bounds_sound a x ha) b h

end AxiomADResearch.ScalarJetExpression
