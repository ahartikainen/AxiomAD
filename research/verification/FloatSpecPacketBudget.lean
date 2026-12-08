import FloatSpecHornerContracts
import FloatSpecRangePrecision
import LogitPolynomialContracts

namespace AxiomADResearch.FloatSpecPacketBudget
open FloatSpecRoundingBudget FloatSpecRangePrecision FloatSpecHornerContracts
open LogitRangeContracts LogitPolynomialContracts
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096
local notation "RN" => roundNearest 53 1024

/-- A uniform invariant for the actual separate multiply/add schedule.
    No per-step rounding premise is supplied: both errors follow from
    FloatSpec. The intentionally conservative bound covers both polynomials. -/
theorem bounded_step (r rh s sh c ch : ℝ)
    (hr : |r| ≤ 35/100) (hrh : |rh| ≤ 35/100)
    (hd : |rh-r| ≤ 3/10^16) (hs : |sh| ≤ 2)
    (he : |sh-s| ≤ 4/10^15) (hc : |c| ≤ 1) (hce : |ch-c| ≤ 1/10^15) :
    let p := RN (RN (sh*rh)+ch)
    |p| ≤ 2 ∧ |p-(s*r+c)| ≤ 4/10^15 := by
  dsimp only
  let m := RN (sh*rh)
  let p := RN (m+ch)
  have hprod : |sh*rh| ≤ 7/10 := by
    rw [abs_mul]
    calc
      _ ≤ 2*(35/100 : ℝ) := mul_le_mul hs hrh (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hm : |m-sh*rh| ≤ 1/10^16 := by
    apply round_abs _ (7/10) _ hprod <;> norm_num [unitRoundoff,halfSubnormal,zpow_neg]
  have hmabs : |m| ≤ 7/10+1/10^16 := by
    have h := abs_sub_le m (sh*rh) 0
    rw [sub_zero,sub_zero] at h
    linarith only [h,hm,hprod]
  have hch : |ch| ≤ 1+1/10^15 := by
    have h := abs_sub_le ch c 0
    simp at h
    linarith only [h,hce,hc]
  have hadd : |m+ch| ≤ 2 := by
    have h := abs_add_le m ch
    linarith only [h,hmabs,hch]
  have hp : |p-(m+ch)| ≤ 3/10^16 := by
    apply round_abs _ 2 _ hadd <;> norm_num [unitRoundoff,halfSubnormal,zpow_neg]
  have hpabs : |p| ≤ 2 := by
    have h := abs_sub_le p (m+ch) 0
    simp at h
    have hh := abs_add_le m ch
    linarith only [h,hp,hh,hmabs,hch]
  have hmix : |sh*rh-s*r| ≤ 2*(3/10^16)+(35/100)*(4/10^15) := by
    rw [show sh*rh-s*r = sh*(rh-r)+r*(sh-s) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul hs hd (abs_nonneg _) (by norm_num))
      (mul_le_mul hr he (abs_nonneg _) (by norm_num))
  refine ⟨hpabs,?_⟩
  calc
    |p-(s*r+c)| ≤ |p-(m+ch)|+|(m+ch)-(s*r+c)| := abs_sub_le _ _ _
    _ ≤ 3/10^16+(|m-sh*rh|+|sh*rh-s*r|+|ch-c|) := by
      apply add_le_add hp
      rw [show (m+ch)-(s*r+c) = (m-sh*rh)+(sh*rh-s*r)+(ch-c) by ring]
      exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ 4/10^15 := by linarith only [hm,hmix,hce]

set_option linter.preferSimp false in
/-- Lift the invariant over any length of the paired coefficient schedule. -/
theorem bounded_horner (r rh s sh : ℝ) (cs : List (ℝ × ℝ))
    (hr : |r| ≤ 35/100) (hrh : |rh| ≤ 35/100) (hd : |rh-r| ≤ 3/10^16)
    (hs : |sh| ≤ 2) (he : |sh-s| ≤ 4/10^15)
    (hc : ∀ a ∈ cs, |a.1| ≤ 1 ∧ |a.2-a.1| ≤ 1/10^15) :
    let p := roundedHorner 53 1024 rh sh (cs.map Prod.snd)
    |p| ≤ 2 ∧ |p-horner r s (cs.map Prod.fst)| ≤ 4/10^15 := by
  induction cs generalizing s sh with
  | nil => exact ⟨hs,he⟩
  | cons a rest ih =>
    have ha := hc a (by simp)
    have h := bounded_step r rh s sh a.1 a.2 hr hrh hd hs he ha.1 ha.2
    simp only [List.map_cons,roundedHorner,horner]
    exact ih _ _ h.1 h.2 (fun b hb => hc b (by simp [hb]))

noncomputable def coefficient (a : Nat × Nat) : ℝ × ℝ :=
  (1/(a.2:ℝ),(numerator a.1:ℝ)/(denominator:ℝ))

set_option linter.preferSimp false in
/-- Use the checked literal words rather than an assumed coefficient table. -/
theorem coefficient_bound (w d : Nat) (h : coeffOK w d = true) :
    |(coefficient (w,d)).1| ≤ 1 ∧
      |(coefficient (w,d)).2-(coefficient (w,d)).1| ≤ 1/10^15 := by
  obtain ⟨q,hq,he⟩ := coeff_sound w d h
  simp only [coeffOK,decide_eq_true_eq] at h
  have hd : (1:ℝ) ≤ d := by exact_mod_cast h.1
  have hh := normal_decode w h.2.1 h.2.2.1
  rw [hh] at hq
  have hq' := Option.some.inj hq
  rw [← hq'] at he
  push_cast at he
  unfold coefficient
  dsimp only
  constructor
  · rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 hd
  · refine he.trans ?_
    apply (div_le_iff₀ (by positivity : 0 < (d:ℝ)*2^53)).2
    norm_num
    linarith only [hd]

def expSeed : Nat × Nat := (4460272573143870729,6227020800)
def expRest : List (Nat × Nat) := (expTable.take 13).reverse

private theorem exp_rest_words : expRest = [(4477122120089393304,479001600), (4493156764026750180,39916800), (4508805057796939612,3628800), (4523617214285662004,362880), (4537941361671905306,40320), (4551452160554016794,5040), (4564047942368979991,720), (4575957461383581969,120), (4586165620538955093,24), (4595172819793696085,6), (4602678819172646912,2), (4607182418800017408,1), (4607182418800017408,1)] := by decide

theorem exp_horner_identity (r : ℝ) :
    horner r (coefficient expSeed).1 ((expRest.map coefficient).map Prod.fst) = expPoly r := by
  rw [exp_rest_words]
  norm_num [expSeed,coefficient,horner,expPoly,Finset.sum_range_succ,Nat.factorial]
  ring

/-- End-to-end error of the exponential polynomial in the rounded FLT
    model, with the integer conversion contract used by range selection.
    The remaining native obligation is ISA correspondence; no native
    `exp`, actual instruction or compiler correctness is assumed here. -/
theorem exp_packet_bound (a : ℝ) (k : ℕ) (ha : 0 ≤ a) (ha' : a ≤ 512)
    (hk : let b := RN (a*(log2eQ:ℝ)); let c := RN (b+1/2)
          (k:ℝ) ≤ c ∧ c < (k:ℝ)+1) :
    let r := RN (RN (RN ((k:ℝ)*(hiQ:ℝ))-a)+RN ((k:ℝ)*(loQ:ℝ)))
    let p := roundedHorner 53 1024 r (coefficient expSeed).2 ((expRest.map coefficient).map Prod.snd)
    |RN (p/2^k)-Real.exp (-a)| ≤ budget 53 1024 (p/2^k)+(41/10^16)/2^k := by
  dsimp only
  let r := RN (RN (RN ((k:ℝ)*(hiQ:ℝ))-a)+RN ((k:ℝ)*(loQ:ℝ)))
  let r0 := (k:ℝ)*Real.log 2-a
  let p := roundedHorner 53 1024 r (coefficient expSeed).2 ((expRest.map coefficient).map Prod.snd)
  have hr := rounded_reduction a k ha ha' hk
  have hr0 : |r0| ≤ 35/100 := (select_rounded a k ha ha' hk).2.trans (by norm_num)
  have hs := coefficient_bound expSeed.1 expSeed.2 (by decide)
  have hseed : |(coefficient expSeed).2| ≤ 2 := by
    have h := abs_sub_le (coefficient expSeed).2 (coefficient expSeed).1 0
    simp at h
    linarith only [h,hs.1,hs.2]
  have hc : ∀ b ∈ expRest.map coefficient, |b.1| ≤ 1 ∧ |b.2-b.1| ≤ 1/10^15 := by
    intro b hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    have hq' : q ∈ expTable := List.mem_of_mem_take (List.mem_reverse.mp hq)
    exact coefficient_bound q.1 q.2 ((List.all_eq_true.mp exp_coefficients.2) q hq')
  have h := bounded_horner r0 r (coefficient expSeed).1 (coefficient expSeed).2
    (expRest.map coefficient) hr0 hr.2.2 hr.2.1 hseed (hs.2.trans (by norm_num)) hc
  rw [exp_horner_identity] at h
  have hpoly : |p-Real.exp r0| ≤ 41/10^16 := by
    have ht := exp_poly_bound r0 hr0
    calc
      _ ≤ |p-expPoly r0|+|expPoly r0-Real.exp r0| := abs_sub_le _ _ _
      _ ≤ _ := by rw [abs_sub_comm (expPoly r0) (Real.exp r0)]; linarith only [h.2,ht]
  rw [exp_range_reduction a k]
  change |RN (p/2^k)-Real.exp r0/2^k| ≤ _
  calc
    _ ≤ |RN (p/2^k)-p/2^k|+|p/2^k-Real.exp r0/2^k| := abs_sub_le _ _ _
    _ ≤ _ := by
      apply add_le_add (round_error 53 1024 (by norm_num) _)
      rw [← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^k)]
      exact div_le_div_of_nonneg_right hpoly (by positivity)

end AxiomADResearch.FloatSpecPacketBudget
