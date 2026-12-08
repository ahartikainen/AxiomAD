import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Basic.Real.Basic

namespace AxiomADResearch.BlockedReductionContracts
open scoped BigOperators

/-! Logical layout for the eight-row predictor blocks. The actual Rust
    packing and loads are tested separately, not extracted by Aeneas. -/
def packedIndex (row col : ℕ) : ℕ := col * 8 + row

theorem packed_bound (row col width : ℕ) (hr : row < 8) (hc : col < width) :
    packedIndex row col < width * 8 := by
  unfold packedIndex
  omega

theorem packed_injective (r s c d : ℕ) (hr : r < 8) (hs : s < 8)
    (h : packedIndex r c = packedIndex s d) : r = s ∧ c = d := by
  unfold packedIndex at h
  omega

theorem packed_decode (r c : ℕ) (hr : r < 8) :
    packedIndex r c % 8 = r ∧ packedIndex r c / 8 = c := by
  unfold packedIndex
  omega

/-- The two four-lane packets are disjoint and every load remains inside
    its column. The eight-lane packet is covered by packed_bound. -/
theorem avx2_lane_bound (packet lane col width : ℕ) (hp : packet < 2)
    (hl : lane < 4) (hc : col < width) :
    packedIndex (4*packet+lane) col < width*8 := by
  apply packed_bound _ _ _ _ hc
  omega

theorem avx2_packet_injective (p q i j c d : ℕ) (hp : p < 2) (hq : q < 2)
    (hi : i < 4) (hj : j < 4)
    (h : packedIndex (4*p+i) c = packedIndex (4*q+j) d) :
    p = q ∧ i = j ∧ c = d := by
  obtain ⟨hrow,hcol⟩ := packed_injective _ _ _ _ (by omega) (by omega) h
  omega

/-- The horizontal reduction of exact per-lane accumulators preserves the
    sum over full packets. This applies to likelihoods, score products and
    directional score products alike, but not to rounded addition. -/
theorem exact_packet_sum {B L : Type} [Fintype B] [Fintype L]
    (f : B → L → ℝ) :
    (∑ l, ∑ b, f b l) = ∑ b, ∑ l, f b l := Finset.sum_comm

end AxiomADResearch.BlockedReductionContracts
