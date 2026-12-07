import ScalarJetExpression
import StableLogDifferenceJet

namespace AxiomADResearch.NamedScalarJets
open ScalarJetAlgebra ScalarJetPrimitives ScalarJetExpression
open BinaryRangeReduction StableRangeCertificates
open Real Filter Set
open scoped Topology
set_option maxHeartbeats 600000

abbrev E := Expr 1
private def arg : E := .arg 0
private def lit (q : ℚ) : E := .lit q
private def inv (a : E) : E := .unary .inv a
private def ex (a : E) : E := .unary .exp a
private def lg (a : E) : E := .unary .log a
private def sqr (a : E) : E := .unary .sqrt a
private def atn (a : E) : E := .unary .atan a
private def plus (a b : E) : E := .plus a b
private def times (a b : E) : E := .times a b
private def minus (a b : E) : E := .plus a (.negative b)
private def divide (a b : E) : E := times a (inv b)
private def scale (c : ℚ) (a : E) : E := times (lit c) a
private def one : E := lit 1

/-- Compile a fixed mathematical recipe. A rewrite need only hold on a
    neighborhood of the true input; its numerical branch is not differentiated. -/
theorem recipe_sound (e : E) (p : Budget) (a : Bounds) (x : ℝ)
    (f : ℝ → ℝ) (b : ScalarJet Bounds) (ha : a.encloses x)
    (h : certifyScalar e p a = some b)
    (he : f =ᶠ[𝓝 x] e.denote (fun _ => id)) :
    ∃ j, IsJet f x j ∧ b.encloses j := by
  obtain ⟨j,hj,hb⟩ := certify_scalar_sound e p a x b ha h
  exact ⟨j,jet_congr hj he,hb⟩

-- All named recipes use the real-function semantics, not an assumed
-- derivative table. Guards may reject an interval rather than assume that
-- a totalized Mathlib function models a singular native operation.

def expm1Recipe : E := minus (ex arg) one

def log1pRecipe : E := lg (plus one arg)

def log2Recipe : E := divide (lg arg) (lg (lit 2))

def log10Recipe : E := divide (lg arg) (lg (lit 10))

def exp2Recipe : E := ex (times (lg (lit 2)) arg)

def invSqrtRecipe : E := inv (sqr arg)

def tanRecipe : E := divide (.unary .sin arg) (.unary .cos arg)

def sinhRecipe : E := scale (1/2) (minus (ex arg) (ex (.negative arg)))

def coshRecipe : E := scale (1/2) (plus (ex arg) (ex (.negative arg)))

-- Both alternative recipes are globally equal. Choose by sign of the
-- enclosure, then certify the selected smooth expression including at zero.
def sigmoidRecipe (positive : Bool) : E :=
  if positive then inv (plus one (ex (.negative arg)))
  else divide (ex arg) (plus one (ex arg))

def softplusRecipe (positive : Bool) : E :=
  if positive then plus arg (lg (plus one (ex (.negative arg))))
  else lg (plus one (ex arg))

def logSigmoidRecipe (positive : Bool) : E :=
  if positive then .negative (lg (plus one (ex (.negative arg))))
  else minus arg (lg (plus one (ex arg)))

def log1mSigmoidRecipe (positive : Bool) : E := .negative (softplusRecipe positive)

def tanhRecipe (positive : Bool) : E :=
  let t := ex (scale (if positive then -2 else 2) arg)
  if positive then divide (minus one t) (plus one t)
  else divide (minus t one) (plus one t)

def logitRecipe : E := lg (divide arg (minus one arg))

def logGapRecipe : E := lg (minus one (ex arg))

def invCloglogRecipe : E := minus one (ex (.negative (ex arg)))

def cloglogRecipe : E := lg (.negative (lg (minus one arg)))

def asinRecipe : E := atn (divide arg (sqr (minus one (.sq arg))))

def acosRecipe : E := minus (scale 2 (atn one)) asinRecipe

def asinhRecipe (positive : Bool) : E :=
  let s := sqr (plus one (.sq arg))
  if positive then lg (plus s arg) else .negative (lg (minus s arg))

def acoshRecipe : E := lg (plus (sqr (minus (.sq arg) one)) arg)

def atanhRecipe : E := scale (1/2) (lg (divide (plus one arg) (minus one arg)))

-- Simplify only the recipe syntax; mathematical equalities below are proved
-- separately. Keeping this list local avoids changing the global simp set.
private theorem div_repr (a b : ℝ) : a*b⁻¹ = a/b := by rw [div_eq_mul_inv]

private theorem sigmoid_denote (s : Bool) (x : ℝ) :
    (sigmoidRecipe s).denote (fun _ => id) x = sigmoid x := by
  cases s
  · simp [sigmoidRecipe,Expr.denote,Unary.denote,divide,times,inv,plus,one,lit,ex,arg,sigmoid,div_repr]
  · simp [sigmoidRecipe,Expr.denote,Unary.denote,inv,plus,one,lit,ex,arg,← one_div,sigmoid_shared_exp,sigmoid]

private theorem softplus_denote (s : Bool) (x : ℝ) :
    (softplusRecipe s).denote (fun _ => id) x = Real.log (1+Real.exp x) := by
  cases s
  · simp [softplusRecipe,Expr.denote,Unary.denote,lg,plus,one,lit,ex,arg]
  · simpa [softplusRecipe,Expr.denote,Unary.denote,lg,plus,one,lit,ex,arg] using (softplus_rewrite x).symm

private theorem log_sigmoid_denote (s : Bool) (x : ℝ) :
    (logSigmoidRecipe s).denote (fun _ => id) x = Real.log (sigmoid x) := by
  rw [log_sigmoid_identity]
  cases s
  · simp [logSigmoidRecipe,Expr.denote,Unary.denote,minus,lg,plus,one,lit,ex,arg]
    rw [softplus_rewrite x]
    ring
  · simp [logSigmoidRecipe,Expr.denote,Unary.denote,lg,plus,one,lit,ex,arg]

private theorem tanh_denote (s : Bool) (x : ℝ) :
    (tanhRecipe s).denote (fun _ => id) x = Real.tanh x := by
  cases s
  · simp [tanhRecipe,Expr.denote,Unary.denote,divide,times,inv,plus,minus,one,lit,ex,arg,scale,Real.tanh_eq]
    rw [Real.exp_neg,show Real.exp (2*x) = Real.exp x*Real.exp x by rw [two_mul,Real.exp_add]]
    field_simp [Real.exp_ne_zero]
    ring
  · simp [tanhRecipe,Expr.denote,Unary.denote,divide,times,inv,plus,minus,one,lit,ex,arg,scale,Real.tanh_eq]
    rw [Real.exp_neg,Real.exp_neg,show Real.exp (2*x) = Real.exp x*Real.exp x by rw [two_mul,Real.exp_add]]
    field_simp [Real.exp_ne_zero]
    ring



theorem expm1_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar (expm1Recipe) p a = some b) :
    ∃ j, IsJet (fun t => Real.exp t-1) x j ∧ b.encloses j := by
  apply recipe_sound _ _ _ _ _ _ ha h
  apply Eventually.of_forall
  intro t
  simp [expm1Recipe,Expr.denote,Unary.denote,minus,one,lit,ex,arg,sub_eq_add_neg]

theorem log1p_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar (log1pRecipe) p a = some b) :
    ∃ j, IsJet (fun t => Real.log (1+t)) x j ∧ b.encloses j := by
  apply recipe_sound _ _ _ _ _ _ ha h
  apply Eventually.of_forall
  intro t
  simp [log1pRecipe,Expr.denote,Unary.denote,lg,plus,one,lit,arg]

theorem log2_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar (log2Recipe) p a = some b) :
    ∃ j, IsJet (Real.logb 2) x j ∧ b.encloses j := by
  apply recipe_sound _ _ _ _ _ _ ha h
  apply Eventually.of_forall
  intro t
  simp [log2Recipe,Expr.denote,Unary.denote,lg,divide,times,inv,lit,arg,Real.logb,div_eq_mul_inv]

theorem log10_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar (log10Recipe) p a = some b) :
    ∃ j, IsJet (Real.logb 10) x j ∧ b.encloses j := by
  apply recipe_sound _ _ _ _ _ _ ha h
  apply Eventually.of_forall
  intro t
  simp [log10Recipe,Expr.denote,Unary.denote,lg,divide,times,inv,lit,arg,Real.logb,div_eq_mul_inv]

theorem exp2_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar (exp2Recipe) p a = some b) :
    ∃ j, IsJet (fun t => (2:ℝ)^t) x j ∧ b.encloses j := by
  apply recipe_sound _ _ _ _ _ _ ha h
  apply Eventually.of_forall
  intro t
  simp [exp2Recipe,Expr.denote,Unary.denote,ex,times,lg,lit,arg,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]

theorem inv_sqrt_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar (invSqrtRecipe) p a = some b) :
    ∃ j, IsJet (fun t => (Real.sqrt t)⁻¹) x j ∧ b.encloses j := by
  apply recipe_sound _ _ _ _ _ _ ha h
  apply Eventually.of_forall
  intro t
  rfl

theorem tan_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar (tanRecipe) p a = some b) :
    ∃ j, IsJet (Real.tan) x j ∧ b.encloses j := by
  apply recipe_sound _ _ _ _ _ _ ha h
  apply Eventually.of_forall
  intro t
  simp [tanRecipe,Expr.denote,Unary.denote,divide,times,inv,arg,Real.tan_eq_sin_div_cos,div_eq_mul_inv]

theorem sinh_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar (sinhRecipe) p a = some b) :
    ∃ j, IsJet (Real.sinh) x j ∧ b.encloses j := by
  apply recipe_sound _ _ _ _ _ _ ha h
  apply Eventually.of_forall
  intro t
  simp [sinhRecipe,Expr.denote,Unary.denote,scale,times,minus,ex,arg,lit,Real.sinh_eq]; ring

theorem cosh_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar (coshRecipe) p a = some b) :
    ∃ j, IsJet (Real.cosh) x j ∧ b.encloses j := by
  apply recipe_sound _ _ _ _ _ _ ha h
  apply Eventually.of_forall
  intro t
  simp [coshRecipe,Expr.denote,Unary.denote,scale,times,plus,ex,arg,lit,Real.cosh_eq]; ring

theorem sigmoid_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar (sigmoidRecipe (decide (0 ≤ a.lo))) p a = some b) :
    ∃ j, IsJet (sigmoid) x j ∧ b.encloses j := by
  apply recipe_sound _ _ _ _ _ _ ha h
  apply Eventually.of_forall
  intro t
  exact (sigmoid_denote _ t).symm

theorem softplus_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar (softplusRecipe (decide (0 ≤ a.lo))) p a = some b) :
    ∃ j, IsJet (fun t => Real.log (1+Real.exp t)) x j ∧ b.encloses j := by
  apply recipe_sound _ _ _ _ _ _ ha h
  apply Eventually.of_forall
  intro t
  exact (softplus_denote _ t).symm

theorem log_sigmoid_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar (logSigmoidRecipe (decide (0 ≤ a.lo))) p a = some b) :
    ∃ j, IsJet (fun t => Real.log (sigmoid t)) x j ∧ b.encloses j := by
  apply recipe_sound _ _ _ _ _ _ ha h
  apply Eventually.of_forall
  intro t
  exact (log_sigmoid_denote _ t).symm

theorem log1m_sigmoid_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar (log1mSigmoidRecipe (decide (0 ≤ a.lo))) p a = some b) :
    ∃ j, IsJet (fun t => Real.log (1-sigmoid t)) x j ∧ b.encloses j := by
  apply recipe_sound _ _ _ _ _ _ ha h
  apply Eventually.of_forall
  intro t
  change Real.log (1-sigmoid t) = _
  rw [log1m_sigmoid_identity]
  change _ = -(softplusRecipe _).denote (fun _ => id) t
  rw [softplus_denote]

theorem tanh_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar (tanhRecipe (decide (0 ≤ a.lo))) p a = some b) :
    ∃ j, IsJet (Real.tanh) x j ∧ b.encloses j := by
  apply recipe_sound _ _ _ _ _ _ ha h
  apply Eventually.of_forall
  intro t
  exact (tanh_denote _ t).symm

def logitCertificate (p : Budget) (a : Bounds) : Option (ScalarJet Bounds) :=
  if 0 < a.lo ∧ a.hi < 1 then certifyScalar (logitRecipe) p a else none

theorem logit_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : logitCertificate p a = some b) :
    ∃ j, IsJet (fun t => Real.log (t/(1-t))) x j ∧ b.encloses j := by
  unfold logitCertificate at h
  split at h
  next hg =>
    apply recipe_sound _ _ _ _ _ _ ha h
    apply Eventually.of_forall
    intro t
    simp [logitRecipe,Expr.denote,Unary.denote,lg,divide,times,inv,minus,one,lit,arg,div_eq_mul_inv,sub_eq_add_neg]
  next _ => contradiction

def log_gapCertificate (p : Budget) (a : Bounds) : Option (ScalarJet Bounds) :=
  if a.hi < 0 then certifyScalar (logGapRecipe) p a else none

theorem log_gap_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : log_gapCertificate p a = some b) :
    ∃ j, IsJet (fun t => Real.log (1-Real.exp t)) x j ∧ b.encloses j := by
  unfold log_gapCertificate at h
  split at h
  next hg =>
    apply recipe_sound _ _ _ _ _ _ ha h
    apply Eventually.of_forall
    intro t
    simp [logGapRecipe,Expr.denote,Unary.denote,lg,minus,one,lit,ex,arg,sub_eq_add_neg]
  next _ => contradiction

theorem inv_cloglog_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar (invCloglogRecipe) p a = some b) :
    ∃ j, IsJet (fun t => 1-Real.exp (-Real.exp t)) x j ∧ b.encloses j := by
  apply recipe_sound _ _ _ _ _ _ ha h
  apply Eventually.of_forall
  intro t
  simp [invCloglogRecipe,Expr.denote,Unary.denote,minus,one,lit,ex,arg,sub_eq_add_neg]

def cloglogCertificate (p : Budget) (a : Bounds) : Option (ScalarJet Bounds) :=
  if 0 < a.lo ∧ a.hi < 1 then certifyScalar (cloglogRecipe) p a else none

theorem cloglog_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : cloglogCertificate p a = some b) :
    ∃ j, IsJet (fun t => Real.log (-Real.log (1-t))) x j ∧ b.encloses j := by
  unfold cloglogCertificate at h
  split at h
  next hg =>
    apply recipe_sound _ _ _ _ _ _ ha h
    apply Eventually.of_forall
    intro t
    simp [cloglogRecipe,Expr.denote,Unary.denote,lg,minus,one,lit,arg,sub_eq_add_neg]
  next _ => contradiction

def asinCertificate (p : Budget) (a : Bounds) : Option (ScalarJet Bounds) :=
  if -1 < a.lo ∧ a.hi < 1 then certifyScalar (asinRecipe) p a else none

theorem asin_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : asinCertificate p a = some b) :
    ∃ j, IsJet (Real.arcsin) x j ∧ b.encloses j := by
  unfold asinCertificate at h
  split at h
  next hg =>
    apply recipe_sound _ _ _ _ _ _ ha h
    have hl : -1 < x := (show (-1:ℝ) < a.lo by exact_mod_cast hg.1).trans_le ha.1
    have hu : x < 1 := ha.2.trans_lt (show (a.hi:ℝ) < 1 by exact_mod_cast hg.2)
    filter_upwards [Ioo_mem_nhds hl hu] with t ht
    rw [Real.arcsin_eq_arctan ht]; simp [asinRecipe,Expr.denote,Unary.denote,atn,divide,times,inv,sqr,minus,one,lit,arg,div_eq_mul_inv,sub_eq_add_neg]
  next _ => contradiction

def acosCertificate (p : Budget) (a : Bounds) : Option (ScalarJet Bounds) :=
  if -1 < a.lo ∧ a.hi < 1 then certifyScalar (acosRecipe) p a else none

theorem acos_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : acosCertificate p a = some b) :
    ∃ j, IsJet (Real.arccos) x j ∧ b.encloses j := by
  unfold acosCertificate at h
  split at h
  next hg =>
    apply recipe_sound _ _ _ _ _ _ ha h
    have hl : -1 < x := (show (-1:ℝ) < a.lo by exact_mod_cast hg.1).trans_le ha.1
    have hu : x < 1 := ha.2.trans_lt (show (a.hi:ℝ) < 1 by exact_mod_cast hg.2)
    filter_upwards [Ioo_mem_nhds hl hu] with t ht
    rw [Real.arccos_eq_pi_div_two_sub_arcsin,Real.arcsin_eq_arctan ht]; simp [acosRecipe,asinRecipe,Expr.denote,Unary.denote,atn,divide,times,inv,sqr,minus,one,lit,arg,scale,Real.arctan_one,div_eq_mul_inv,sub_eq_add_neg]; ring
  next _ => contradiction

theorem asinh_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : certifyScalar (asinhRecipe (decide (0 ≤ a.lo))) p a = some b) :
    ∃ j, IsJet (Real.arsinh) x j ∧ b.encloses j := by
  apply recipe_sound _ _ _ _ _ _ ha h
  apply Eventually.of_forall
  intro t
  unfold asinhRecipe; split
  · simp [Expr.denote,Unary.denote,lg,plus,one,lit,arg,sqr,Real.arsinh,add_comm]
  · rw [← neg_neg t,Real.arsinh_neg]; simp [Expr.denote,Unary.denote,lg,minus,plus,one,lit,arg,sqr,Real.arsinh,add_comm]

def acoshCertificate (p : Budget) (a : Bounds) : Option (ScalarJet Bounds) :=
  if 1 < a.lo then certifyScalar (acoshRecipe) p a else none

theorem acosh_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : acoshCertificate p a = some b) :
    ∃ j, IsJet (Real.arcosh) x j ∧ b.encloses j := by
  unfold acoshCertificate at h
  split at h
  next hg =>
    apply recipe_sound _ _ _ _ _ _ ha h
    apply Eventually.of_forall
    intro t
    simp [acoshRecipe,Expr.denote,Unary.denote,lg,plus,one,lit,arg,sqr,minus,Real.arcosh,sub_eq_add_neg,add_comm]
  next _ => contradiction

def atanhCertificate (p : Budget) (a : Bounds) : Option (ScalarJet Bounds) :=
  if -1 < a.lo ∧ a.hi < 1 then certifyScalar (atanhRecipe) p a else none

theorem atanh_certificate_sound (p : Budget) (a : Bounds) (x : ℝ)
    (b : ScalarJet Bounds) (ha : a.encloses x) (h : atanhCertificate p a = some b) :
    ∃ j, IsJet (Real.artanh) x j ∧ b.encloses j := by
  unfold atanhCertificate at h
  split at h
  next hg =>
    apply recipe_sound _ _ _ _ _ _ ha h
    have hl : -1 < x := (show (-1:ℝ) < a.lo by exact_mod_cast hg.1).trans_le ha.1
    have hu : x < 1 := ha.2.trans_lt (show (a.hi:ℝ) < 1 by exact_mod_cast hg.2)
    filter_upwards [Ioo_mem_nhds hl hu] with t ht
    rw [Real.artanh_eq_half_log ⟨ht.1.le,ht.2.le⟩]; simp [atanhRecipe,Expr.denote,Unary.denote,scale,lg,divide,times,inv,minus,plus,one,lit,arg,div_eq_mul_inv,sub_eq_add_neg]
  next _ => contradiction

end AxiomADResearch.NamedScalarJets
