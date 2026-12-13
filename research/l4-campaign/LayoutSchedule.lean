import Lean

/-! Independent natural-number model of the left-to-right matrix product
schedule. These are reference bounds, not a proof of the Rust Vec loops. -/
namespace AxiomAD.L4Campaign.LayoutSchedule
set_option autoImplicit false

-- A dot product with k terms emits k multiplications and k-1 additions.
def perCell (k : Nat) : Nat := k + (k-1)
def cellBase (inputs k cell : Nat) : Nat := inputs + cell * perCell k
def productAt (inputs k cell j : Nat) : Nat := cellBase inputs k cell + (if j = 0 then 0 else 2*j-1)
def accumAt (inputs k cell j : Nat) : Nat := cellBase inputs k cell + 2*j
def outputAt (inputs k cell : Nat) : Nat := accumAt inputs k cell (k-1)

theorem dot_block_size (k : Nat) (hk : 0 < k) : perCell k = 2*(k-1)+1 := by
  unfold perCell; omega

theorem product_in_block (inputs k cell j : Nat) (hj : j < k) :
    cellBase inputs k cell ≤ productAt inputs k cell j ∧
    productAt inputs k cell j < cellBase inputs k cell + perCell k := by
  unfold productAt perCell
  split <;> omega

theorem accum_in_block (inputs k cell j : Nat) (hj : j < k) :
    cellBase inputs k cell ≤ accumAt inputs k cell j ∧
    accumAt inputs k cell j < cellBase inputs k cell + perCell k := by
  unfold accumAt perCell; omega

theorem product_precedes_add (inputs k cell j : Nat) (hj : 0 < j) :
    productAt inputs k cell j < accumAt inputs k cell j := by
  unfold productAt accumAt
  simp [Nat.ne_of_gt hj]; omega

theorem previous_accum_precedes_product (inputs k cell j : Nat) (hj : 0 < j) :
    accumAt inputs k cell (j-1) < productAt inputs k cell j := by
  unfold productAt accumAt
  simp [Nat.ne_of_gt hj]; omega

theorem output_last (inputs k cell : Nat) (hk : 0 < k) :
    outputAt inputs k cell + 1 = cellBase inputs k (cell+1) := by
  unfold outputAt accumAt cellBase
  rw [Nat.add_mul, Nat.one_mul, dot_block_size k hk]
  omega

theorem cell_blocks_disjoint (inputs k c d : Nat) (hcd : c < d) :
    cellBase inputs k c + perCell k ≤ cellBase inputs k d := by
  have h := Nat.mul_le_mul_right (perCell k) (show c+1 ≤ d by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  unfold cellBase; omega

theorem output_within_tape (inputs k cell cells : Nat) (hk : 0 < k) (hc : cell < cells) :
    outputAt inputs k cell < inputs + cells*perCell k := by
  have h := output_last inputs k cell hk
  have hm := Nat.mul_le_mul_right (perCell k) (show cell+1 ≤ cells by omega)
  unfold cellBase at h; omega

theorem left_right_disjoint (rows inner cols r c j : Nat)
    (hr : r < rows) (hc : c < cols) (hj : j < inner) :
    r*inner+j < rows*inner ∧ rows*inner ≤ rows*inner+j*cols+c ∧
    rows*inner+j*cols+c < rows*inner+inner*cols := by
  have hl := Nat.mul_le_mul_right inner (show r+1 ≤ rows by omega)
  have hb := Nat.mul_le_mul_right cols (show j+1 ≤ inner by omega)
  rw [Nat.add_mul, Nat.one_mul] at hl hb
  omega

end AxiomAD.L4Campaign.LayoutSchedule
