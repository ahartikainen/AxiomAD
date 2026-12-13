import SeedPolicy
open Aeneas Aeneas.Std Result seed_policy
set_option maxHeartbeats 100000
-- control: wrong_seed_length
example : tape_len 1#usize 1#usize 0#usize 1#usize ⦃ r => r.map (fun v => v.val) = some 1 ⦄ := by
  unfold tape_len
  repeat' first | step | split
  all_goals simp [LIMIT] at *
  all_goals scalar_tac

-- control: wrong_activity
example : mask_direction 0#u64 1#u64 true ⦃ r => r = some 1#u64 ⦄ := by
  unfold mask_direction finite
  repeat' first | step | split
  all_goals simp at *
  all_goals scalar_tac

-- control: wrong_nonfinite_classification
example : finite 9218868437227405312#u64 ⦃ r => r = false ⦄ := by
  unfold finite
  repeat' step
  have h : i1 = 2047#u64 := by scalar_tac
  simp [h]

-- control: wrong_sd_extent
example : reduction_extent 2#usize .SampleSd ⦃ r => r.map (fun (i,o,t) => (i.val,o.val,t.val)) = some (4,9,13) ⦄ := by
  unfold reduction_extent
  repeat' first | step | split
  all_goals simp [LIMIT] at *
  all_goals scalar_tac

-- control: wrong_matrix_extent
example : matmul_extent 1#usize 2#usize 1#usize ⦃ r => r.map (fun (l,b,i,p,t) => (l.val,b.val,i.val,p.val,t.val)) = some (2,2,4,3,7) ⦄ := by
  unfold matmul_extent bounded_mul bounded_add
  repeat' first | step | split
  all_goals simp [LIMIT] at *
  all_goals scalar_tac

