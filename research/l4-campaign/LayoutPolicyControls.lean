import LayoutPolicy
open Aeneas Aeneas.Std Result layout_policy
set_option maxHeartbeats 100000
-- control: wrong_row_offset
example : row_major 1#usize 3#usize 2#usize 6#usize ⦃ r => r.map (fun v => v.val) = some 5 ⦄ := by
  unfold row_major bounded_mul bounded_add
  (repeat' first | step | split) <;> simp [LIMIT] at * <;>
    (repeat' split) <;> simp_all <;> scalar_tac

-- control: wrong_span_boundary
example : offset_index 2#usize 3#usize 5#usize ⦃ r => r = none ⦄ := by
  unfold offset_index bounded_add
  (repeat' first | step | split) <;> simp [LIMIT] at *
  (repeat' split) <;> simp_all

-- control: wrong_operand_boundary
example : step_target 2#usize 1#usize 0#usize 3#usize ⦃ r => r = none ⦄ := by
  unfold step_target bounded_add
  (repeat' first | step | split) <;> simp [LIMIT] at *
  (repeat' split) <;> simp_all
