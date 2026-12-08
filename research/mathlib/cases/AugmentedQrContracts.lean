import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AxiomADResearch.AugmentedQrContracts
open scoped BigOperators

/-- One exact Givens rotation preserves every pair of column inner products.
The native factorization is checked against the original augmented Gram
matrix; it is not assumed to implement these identities exactly. -/
theorem givens_inner (c s a b x y : ℝ) (h : c*c+s*s=1) :
    (c*a+s*b)*(c*x+s*y)+(-s*a+c*b)*(-s*x+c*y)=a*x+b*y := by
  calc
    _ = (c*c+s*s)*(a*x+b*y) := by ring
    _ = _ := by rw [h, one_mul]

theorem givens_norm (c s a b : ℝ) (h : c*c+s*s=1) :
    (c*a+s*b)^2+(-s*a+c*b)^2=a^2+b^2 := by
  simpa only [pow_two] using givens_inner c s a b a b h

/-- Augment X with y; the evaluation vector is (beta,-1), so the
residual is a dot product, including the final triangular residual row. -/
def gram (A : Fin n → Fin p → ℝ) (j k : Fin p) : ℝ := ∑ i, A i j*A i k

def action (G : Fin p → Fin p → ℝ) (x : Fin p → ℝ) (j : Fin p) : ℝ :=
  ∑ k, G j k*x k

def bilinear (G : Fin p → Fin p → ℝ) (x y : Fin p → ℝ) : ℝ :=
  ∑ j, x j*action G y j

def rss (G : Fin p → Fin p → ℝ) (x : Fin p → ℝ) : ℝ := bilinear G x x

def l1 (x : Fin p → ℝ) : ℝ := ∑ j, |x j|

theorem gram_symmetric (A : Fin n → Fin p → ℝ) (j k : Fin p) :
    gram A j k = gram A k j := by
  unfold gram
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gram_action (A : Fin n → Fin p → ℝ) (x : Fin p → ℝ) (j : Fin p) :
    action (gram A) x j = ∑ i, A i j*(∑ k, A i k*x k) := by
  simp only [action, gram, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem gram_bilinear (A : Fin n → Fin p → ℝ) (x y : Fin p → ℝ) :
    bilinear (gram A) x y = ∑ i, (∑ j, A i j*x j)*(∑ k, A i k*y k) := by
  simp only [bilinear, gram_action]
  calc
    _ = ∑ j, ∑ i, x j*(A i j*(∑ k, A i k*y k)) := by
      simp only [Finset.mul_sum]
    _ = ∑ i, ∑ j, x j*(A i j*(∑ k, A i k*y k)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem gram_rss (A : Fin n → Fin p → ℝ) (x : Fin p → ℝ) :
    rss (gram A) x = ∑ i, (∑ j, A i j*x j)^2 := by
  simpa only [rss, pow_two] using gram_bilinear A x x

theorem l1_nonnegative (x : Fin p → ℝ) : 0 ≤ l1 x := by
  unfold l1
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Uniform entrywise absolute Gram budget, independently of the method
that produced the factor. No full-rank premise and no relative-error claim
near an exact zero. -/
theorem action_error (G F : Fin p → Fin p → ℝ) (x : Fin p → ℝ) (eps : ℝ)
    (h : ∀ j k, |G j k-F j k| ≤ eps) (j : Fin p) :
    |action G x j-action F x j| ≤ eps*l1 x := by
  have he : action G x j-action F x j = ∑ k, (G j k-F j k)*x k := by
    simp only [action, sub_mul, Finset.sum_sub_distrib]
  rw [he, l1, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h j k) (abs_nonneg _)

theorem bilinear_error (G F : Fin p → Fin p → ℝ) (x y : Fin p → ℝ) (eps : ℝ)
    (h : ∀ j k, |G j k-F j k| ≤ eps) :
    |bilinear G x y-bilinear F x y| ≤ eps*l1 x*l1 y := by
  have he : bilinear G x y-bilinear F x y = ∑ j, x j*(action G y j-action F y j) := by
    simp only [bilinear, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ j, |x j*(action G y j-action F y j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |x j| *(eps*l1 y) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (action_error G F y eps h j) (abs_nonneg _)
    _ = eps*l1 x*l1 y := by rw [← Finset.sum_mul, ← l1]; ring

theorem rss_error (G F : Fin p → Fin p → ℝ) (x : Fin p → ℝ) (eps : ℝ)
    (h : ∀ j k, |G j k-F j k| ≤ eps) :
    |rss G x-rss F x| ≤ eps*(l1 x)^2 := by
  simpa only [rss, pow_two, mul_assoc] using bilinear_error G F x x eps h

/-- A compressed active-scale target must retain N, not the factor's row count M. -/
theorem count_compensation (q inv2 scale N M : ℝ) :
    (-q*inv2/2-M*scale)-(N-M)*scale = -q*inv2/2-N*scale := by ring

theorem count_score_compensation (q inv2 N M : ℝ) :
    (q*inv2-M)-(N-M)=q*inv2-N := by ring

theorem count_compensation_deriv (N M : ℝ) (s : ℝ → ℝ) (ds t : ℝ)
    (h : HasDerivAt s ds t) :
    HasDerivAt (fun z => -(N-M)*s z) (-(N-M)*ds) t := h.const_mul _

/-- If the augmented Gram is admitted, the fixed-normal HVP has a
componentwise compression error independent of the current beta. -/
theorem fixed_hvp_error (G F : Fin p → Fin p → ℝ) (d : Fin p → ℝ) (eps : ℝ)
    (h : ∀ j k, |G j k-F j k| ≤ eps) (j : Fin p) :
    |-action G d j-(-action F d j)| ≤ eps*l1 d := by
  rw [show -action G d j-(-action F d j)=-(action G d j-action F d j) by ring, abs_neg]
  exact action_error G F d eps h j

/-- The factor affects only the residual polynomial. Multiply its error
budget by the inverse squared scale for the local target. -/
theorem target_error (G F : Fin p → Fin p → ℝ) (x : Fin p → ℝ) (eps w offset : ℝ)
    (h : ∀ j k, |G j k-F j k| ≤ eps) (hw : 0 ≤ w) :
    |-w*rss G x/2-offset-(-w*rss F x/2-offset)| ≤ w/2*(eps*(l1 x)^2) := by
  rw [show -w*rss G x/2-offset-(-w*rss F x/2-offset)=-(w/2)*(rss G x-rss F x) by ring,
    abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ w/2 by positivity)]
  exact mul_le_mul_of_nonneg_left (rss_error G F x eps h) (by positivity)

/-- Coefficient HVP for log-scale normal, in augmented coordinates.
The last coordinate of the parameter direction is zero in applications. -/
def betaHvp (G : Fin p → Fin p → ℝ) (x d : Fin p → ℝ) (w ds : ℝ) (j : Fin p) : ℝ :=
  -w*action G d j+2*w*ds*action G x j

theorem beta_hvp_error (G F : Fin p → Fin p → ℝ) (x d : Fin p → ℝ) (eps w ds : ℝ)
    (h : ∀ j k, |G j k-F j k| ≤ eps) (hw : 0 ≤ w) (j : Fin p) :
    |betaHvp G x d w ds j-betaHvp F x d w ds j| ≤
      w*(eps*l1 d)+2*w* |ds| *(eps*l1 x) := by
  rw [show betaHvp G x d w ds j-betaHvp F x d w ds j =
      (-w)*(action G d j-action F d j)+2*w*ds*(action G x j-action F x j) by
        unfold betaHvp; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_neg, abs_of_nonneg hw, abs_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ 2*w by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_left (action_error G F d eps h j) hw)
    (mul_le_mul_of_nonneg_left (action_error G F x eps h j) (by positivity))

/-- Scale component of the HVP; the original observation count is constant,
so its derivative vanishes. -/
def scaleHvp (G : Fin p → Fin p → ℝ) (x d : Fin p → ℝ) (w ds : ℝ) : ℝ :=
  2*w*bilinear G d x-2*w*ds*rss G x

theorem scale_hvp_error (G F : Fin p → Fin p → ℝ) (x d : Fin p → ℝ) (eps w ds : ℝ)
    (h : ∀ j k, |G j k-F j k| ≤ eps) (hw : 0 ≤ w) :
    |scaleHvp G x d w ds-scaleHvp F x d w ds| ≤
      2*w*(eps*l1 d*l1 x)+2*w* |ds| *(eps*(l1 x)^2) := by
  rw [show scaleHvp G x d w ds-scaleHvp F x d w ds =
      (2*w)*(bilinear G d x-bilinear F d x)-(2*w*ds)*(rss G x-rss F x) by
        unfold scaleHvp; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*w by positivity), abs_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ 2*w by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_left (bilinear_error G F d x eps h) (by positivity))
    (mul_le_mul_of_nonneg_left (rss_error G F x eps h) (by positivity))

/-- The arithmetic provider must produce outward bounds for endpoints.
These real-order lemmas state exactly what interval accumulation requires. -/
theorem interval_sum_sound (a b alo ahi blo bhi lo hi : ℝ)
    (ha : alo ≤ a ∧ a ≤ ahi) (hb : blo ≤ b ∧ b ≤ bhi)
    (hl : lo ≤ alo+blo) (hu : ahi+bhi ≤ hi) : lo ≤ a+b ∧ a+b ≤ hi := by
  exact ⟨hl.trans (add_le_add ha.1 hb.1), (add_le_add ha.2 hb.2).trans hu⟩

theorem interval_difference_sound (a b alo ahi blo bhi lo hi : ℝ)
    (ha : alo ≤ a ∧ a ≤ ahi) (hb : blo ≤ b ∧ b ≤ bhi)
    (hl : lo ≤ alo-bhi) (hu : ahi-blo ≤ hi) : lo ≤ a-b ∧ a-b ≤ hi := by
  exact ⟨hl.trans (sub_le_sub ha.1 hb.2), (sub_le_sub ha.2 hb.1).trans hu⟩

theorem interval_abs_bound (x lo hi : ℝ) (h : lo ≤ x ∧ x ≤ hi) :
    |x| ≤ max |lo| |hi| := by
  apply abs_le.mpr
  constructor
  · exact ((neg_le_neg (le_max_left |lo| |hi|)).trans (neg_abs_le lo)).trans h.1
  · exact h.2.trans ((le_abs_self hi).trans (le_max_right _ _))

theorem beta_score_error (G F : Fin p → Fin p → ℝ) (x : Fin p → ℝ) (eps w : ℝ)
    (h : ∀ j k, |G j k-F j k| ≤ eps) (hw : 0 ≤ w) (j : Fin p) :
    |-w*action G x j-(-w*action F x j)| ≤ w*(eps*l1 x) := by
  rw [show -w*action G x j-(-w*action F x j)=(-w)*(action G x j-action F x j) by ring,
    abs_mul, abs_neg, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (action_error G F x eps h j) hw

theorem scale_score_error (G F : Fin p → Fin p → ℝ) (x : Fin p → ℝ) (eps w N : ℝ)
    (h : ∀ j k, |G j k-F j k| ≤ eps) (hw : 0 ≤ w) :
    |(w*rss G x-N)-(w*rss F x-N)| ≤ w*(eps*(l1 x)^2) := by
  rw [show (w*rss G x-N)-(w*rss F x-N)=w*(rss G x-rss F x) by ring,
    abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (rss_error G F x eps h) hw

/-- Both signs of the recognized residual have identical real targets. -/
theorem residual_sign (x y : Fin n → ℝ) :
    (∑ i, (x i-y i)^2) = ∑ i, (y i-x i)^2 := by
  apply Finset.sum_congr rfl
  intro i _
  ring

end AxiomADResearch.AugmentedQrContracts
