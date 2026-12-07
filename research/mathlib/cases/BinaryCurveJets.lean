import NamedScalarJets

namespace AxiomADResearch.BinaryCurveJets
open ScalarJetAlgebra ScalarJetPrimitives ScalarJetExpression
open BinaryRangeReduction StableRangeCertificates
open Real Filter Set
open scoped Topology
set_option maxHeartbeats 600000

abbrev E := Expr 2
private def left : E := .arg 0
private def right : E := .arg 1
private def plus (a b : E) : E := .plus a b
private def minus (a b : E) : E := .plus a (.negative b)
private def ex (a : E) : E := .unary .exp a
private def lg (a : E) : E := .unary .log a
private def one : E := .lit 1

/-- The order of the two operands is explicit in the expression arity. -/
def powerRecipe : E := ex (.times (lg left) right)

def hypotRecipe : E := .unary .sqrt (plus (.sq left) (.sq right))

def logAddExpRecipe (leftAnchor : Bool) : E :=
  if leftAnchor then plus left (lg (plus one (ex (minus right left))))
  else plus right (lg (plus one (ex (minus left right))))

/-- The anchor is an evaluation-plan choice, not a differentiation of max. -/
def logAddExpCertificate (p : Budget) (args : Fin 2 → ScalarJet Bounds) : Option (ScalarJet Bounds) :=
  (logAddExpRecipe (decide ((args 1).value.hi ≤ (args 0).value.hi))).certify p args

def powerCertificate (p : Budget) (args : Fin 2 → ScalarJet Bounds) : Option (ScalarJet Bounds) :=
  if 0 < (args 0).value.lo then powerRecipe.certify p args else none

/-- Both base and exponent can vary along arbitrary locally twice
    differentiable curves; the input second derivatives are not discarded. -/
theorem power_certificate_sound (p : Budget) (f : Fin 2 → ℝ → ℝ) (x : ℝ)
    (j : Fin 2 → ScalarJet ℝ) (args : Fin 2 → ScalarJet Bounds)
    (hj : ∀ i, IsJet (f i) x (j i)) (hb : ∀ i, (args i).encloses (j i))
    (b : ScalarJet Bounds) (h : powerCertificate p args = some b) :
    ∃ v, IsJet (fun t => f 0 t ^ f 1 t) x v ∧ b.encloses v := by
  unfold powerCertificate at h
  split at h
  next hp =>
    obtain ⟨v,hv,he⟩ := expression_sound powerRecipe p f x j args hj hb b h
    have hx : 0 < f 0 x := by
      rw [← (hj 0).value_eq]
      exact (show (0:ℝ) < (args 0).value.lo by exact_mod_cast hp).trans_le (hb 0).1.1
    have hn := continuousAt_const.eventually_lt (hj 0).first_deriv.continuousAt hx
    refine ⟨v,jet_congr hv ?_,he⟩
    filter_upwards [hn] with t ht
    exact Real.rpow_def_of_pos ht _
  next _ => contradiction

/-- Hypotenuse/dense two-coordinate norm away from the zero norm, with
    sound numerical rejection when the domain cannot be established. -/
theorem hypot_certificate_sound (p : Budget) (f : Fin 2 → ℝ → ℝ) (x : ℝ)
    (j : Fin 2 → ScalarJet ℝ) (args : Fin 2 → ScalarJet Bounds)
    (hj : ∀ i, IsJet (f i) x (j i)) (hb : ∀ i, (args i).encloses (j i))
    (b : ScalarJet Bounds) (h : hypotRecipe.certify p args = some b) :
    ∃ v, IsJet (fun t => Real.sqrt ((f 0 t)^2+(f 1 t)^2)) x v ∧ b.encloses v :=
  expression_sound hypotRecipe p f x j args hj hb b h

theorem log_add_exp_anchor_left (u v : ℝ) :
    Real.log (Real.exp u+Real.exp v) = u+Real.log (1+Real.exp (v-u)) := by
  have he : Real.exp u*(1+Real.exp (v-u)) = Real.exp u+Real.exp v := by
    rw [mul_add,mul_one,← Real.exp_add,show u+(v-u)=v by ring]
  rw [← he,Real.log_mul (Real.exp_ne_zero u) (by positivity),Real.log_exp]

theorem log_add_exp_anchor_right (u v : ℝ) :
    Real.log (Real.exp u+Real.exp v) = v+Real.log (1+Real.exp (u-v)) := by
  rw [add_comm (Real.exp u) (Real.exp v)]
  exact log_add_exp_anchor_left v u

theorem log_add_exp_certificate_sound (p : Budget) (f : Fin 2 → ℝ → ℝ) (x : ℝ)
    (j : Fin 2 → ScalarJet ℝ) (args : Fin 2 → ScalarJet Bounds)
    (hj : ∀ i, IsJet (f i) x (j i)) (hb : ∀ i, (args i).encloses (j i))
    (b : ScalarJet Bounds) (h : logAddExpCertificate p args = some b) :
    ∃ v, IsJet (fun t => Real.log (Real.exp (f 0 t)+Real.exp (f 1 t))) x v ∧ b.encloses v := by
  unfold logAddExpCertificate at h
  obtain ⟨v,hv,he⟩ := expression_sound _ p f x j args hj hb b h
  refine ⟨v,jet_congr hv ?_,he⟩
  apply Eventually.of_forall
  intro t
  unfold logAddExpRecipe
  split
  · simpa [Expr.denote,Unary.denote,plus,lg,one,ex,minus,left,right,sub_eq_add_neg] using
      log_add_exp_anchor_left (f 0 t) (f 1 t)
  · simpa [Expr.denote,Unary.denote,plus,lg,one,ex,minus,left,right,sub_eq_add_neg] using
      log_add_exp_anchor_right (f 0 t) (f 1 t)

/-- Admission is a separate layer from obtaining an enclosing interval.
    A certificate can be mathematically sound yet too wide for a requested
    absolute error budget. Never report success based solely on `some`. -/
def acceptJet (b : ScalarJet Bounds) (reported tolerance : ScalarJet ℚ) : Bool :=
  b.value.accept reported.value tolerance.value &&
    b.first.accept reported.first tolerance.first &&
    b.second.accept reported.second tolerance.second

theorem accept_jet_sound (b : ScalarJet Bounds) (j : ScalarJet ℝ)
    (reported tolerance : ScalarJet ℚ) (hb : b.encloses j) (h : acceptJet b reported tolerance = true) :
    |(reported.value:ℝ)-j.value| ≤ (tolerance.value:ℝ) ∧
    |(reported.first:ℝ)-j.first| ≤ (tolerance.first:ℝ) ∧
    |(reported.second:ℝ)-j.second| ≤ (tolerance.second:ℝ) := by
  simp only [acceptJet,Bool.and_eq_true] at h
  exact ⟨Bounds.accept_sound _ _ _ _ hb.1 h.1.1,
    Bounds.accept_sound _ _ _ _ hb.2.1 h.1.2,
    Bounds.accept_sound _ _ _ _ hb.2.2 h.2⟩

theorem expression_admission_sound {n : ℕ} (e : Expr n) (p : Budget) (f : Fin n → ℝ → ℝ)
    (x : ℝ) (j : Fin n → ScalarJet ℝ) (args : Fin n → ScalarJet Bounds)
    (hj : ∀ i, IsJet (f i) x (j i)) (hb : ∀ i, (args i).encloses (j i))
    (b : ScalarJet Bounds) (h : e.certify p args = some b)
    (reported tolerance : ScalarJet ℚ) (ht : acceptJet b reported tolerance = true) :
    |(reported.value:ℝ)-e.denote f x| ≤ (tolerance.value:ℝ) ∧
    |(reported.first:ℝ)-deriv (e.denote f) x| ≤ (tolerance.first:ℝ) ∧
    |(reported.second:ℝ)-deriv (deriv (e.denote f)) x| ≤ (tolerance.second:ℝ) := by
  obtain ⟨v,hv,he⟩ := expression_sound e p f x j args hj hb b h
  obtain ⟨h0,h1,h2⟩ := accept_jet_sound b v reported tolerance he ht
  exact ⟨hv.value_eq ▸ h0,hv.first_deriv.deriv.symm ▸ h1,hv.second_deriv.deriv.symm ▸ h2⟩

end AxiomADResearch.BinaryCurveJets
