import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AxiomADResearch.QuotientError

/-- Error propagation for a reciprocal with a certified distance from zero.
    Both numerator and denominator may already carry error. The input bound
    is expressed using the computed denominator, not the unknown exact one. -/
theorem denominator_margin (y yh ey : ℝ) (hy : |yh-y| ≤ ey) (h : ey < |yh|) :
    0 < |yh|-ey ∧ |yh|-ey ≤ |y| := by
  have htri : |yh| ≤ |yh-y|+|y| := by
    calc
      _ = |(yh-y)+y| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  exact ⟨by linarith,by linarith⟩

theorem reciprocal_error (y yh ey : ℝ) (hy : |yh-y| ≤ ey) (h : ey < |yh|) :
    |yh⁻¹-y⁻¹| ≤ ey/(|yh| *(|yh|-ey)) := by
  obtain ⟨hm,hmy⟩ := denominator_margin y yh ey hy h
  have hey : 0 ≤ ey := (abs_nonneg _).trans hy
  have hya : 0 < |y| := hm.trans_le hmy
  have hyh : 0 < |yh| := hey.trans_lt h
  have hn : y ≠ 0 := abs_pos.mp hya
  have hnh : yh ≠ 0 := abs_pos.mp hyh
  have he : yh⁻¹-y⁻¹ = (y-yh)/(yh*y) := by field_simp [hn,hnh]
  rw [he,abs_div,abs_mul,abs_sub_comm y yh]
  exact (div_le_div_of_nonneg_right hy (by positivity)).trans
    (div_le_div_of_nonneg_left hey (by positivity) (mul_le_mul_of_nonneg_left hmy (abs_nonneg _)))

/-- Perturbed division including an independent local rounding contract
    at the computed operands. No relative-error assumption near zero. -/
theorem division_error (x y xh yh ex ey out er : ℝ)
    (hx : |xh-x| ≤ ex) (hy : |yh-y| ≤ ey) (h : ey < |yh|)
    (hr : |out-xh/yh| ≤ er) :
    |out-x/y| ≤ er+ex/|yh|+(|xh|+ex)*(ey/(|yh| *(|yh|-ey))) := by
  have hex : 0 ≤ ex := (abs_nonneg _).trans hx
  have hab : |x| ≤ |xh|+ex := by
    calc
      _ = |xh+(x-xh)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (by rwa [abs_sub_comm]))
  have hrec := reciprocal_error y yh ey hy h
  have he : xh/yh-x/y = (xh-x)/yh+x*(yh⁻¹-y⁻¹) := by
    simp only [div_eq_mul_inv]
    ring
  calc
    _ ≤ |out-xh/yh|+|xh/yh-x/y| := abs_sub_le _ _ _
    _ ≤ er+(ex/|yh|+(|xh|+ex)*(ey/(|yh| *(|yh|-ey)))) := by
      apply add_le_add hr
      rw [he]
      apply (abs_add_le _ _).trans
      rw [abs_div,abs_mul]
      apply add_le_add (div_le_div_of_nonneg_right hx (abs_nonneg _))
      exact mul_le_mul hab hrec (abs_nonneg _) (by positivity)
    _ = _ := by ring

end AxiomADResearch.QuotientError
