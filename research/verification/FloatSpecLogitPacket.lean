import FloatSpecPacketBudget

namespace AxiomADResearch.FloatSpecLogitPacket
open FloatSpecRoundingBudget FloatSpecRangePrecision FloatSpecHornerContracts
open FloatSpecPacketBudget LogitRangeContracts LogitPolynomialContracts
open scoped BigOperators
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096
local notation "RN" => roundNearest 53 1024

noncomputable def logT (q : ℝ) : ℝ := RN (q / RN (2+q))
noncomputable def logT2 (q : ℝ) : ℝ := RN (logT q * logT q)
def logSeed : Nat × Nat := (4584809698070499460,31)
def logRest : List (Nat × Nat) := (logTable.take 15).reverse

private theorem log_rest_words : logRest = [(4585130310279789462,29), (4585498420594159464,27), (4585925428558828667,25), (4586426698778222948,23), (4587023449039406616,21), (4587745830934523688,19), (4588638185040256542,17), (4589468260265693457,15), (4590207312512236308,13), (4591215111030249286,11), (4592670820000712476,9), (4594314991293244562,7), (4596373779694328218,5), (4599676419421066581,3), (4607182418800017408,1)] := by decide

/-- The extra 1% in the input range admits small positive approximation
    errors at q=1 without assuming the exponential packet is clipped. -/
theorem extended_argument (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 101/100) :
    0 ≤ logArg q ∧ logArg q ≤ 34/100 := by
  unfold logArg
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : 0 < 2+q)).2
    linarith

/-- Exact tail bound on the slightly extended packet domain. -/
theorem extended_log_tail (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 101/100) :
    |Real.log (1+q)-logPoly q| ≤ logArg q/10^14 := by
  have ht := extended_argument q h0 h1
  have habs : |logArg q| < 1 := by rw [abs_of_nonneg ht.1]; linarith only [ht.2]
  have h := Real.sum_range_sub_log_div_le habs 16
  rw [log_arg_identity q h0,abs_of_nonneg ht.1] at h
  have htail : |Real.log (1+q)-logPoly q| ≤ 2*(logArg q)^33/(1-(logArg q)^2) := by
    unfold logPoly
    rw [show Real.log (1+q) - 2 * (∑ i ∈ range 16, logArg q ^ (2*i+1)/(2*i+1)) =
        2 * (1/2 * Real.log (1+q) - ∑ i ∈ range 16, logArg q ^ (2*i+1)/(2*i+1)) by ring,
      abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    simpa only [Nat.reduceMul,Nat.reduceAdd,mul_div_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  have hsq : (logArg q)^2 ≤ (34/100:ℝ)^2 := pow_le_pow_left₀ ht.1 ht.2 _
  have hden : 0 < 1-(logArg q)^2 := by linarith
  refine htail.trans ((div_le_iff₀ hden).2 ?_)
  have hp : (logArg q)^32 ≤ (34/100:ℝ)^32 := pow_le_pow_left₀ ht.1 ht.2 _
  have ha : 2*(logArg q)^32 ≤ (1-(logArg q)^2)/10^14 := by
    calc
      2*(logArg q)^32 ≤ 2*(34/100:ℝ)^32 := by linarith
      _ ≤ (1-(34/100:ℝ)^2)/10^14 := by norm_num
      _ ≤ (1-(logArg q)^2)/10^14 := by linarith
  have hh := mul_le_mul_of_nonneg_right ha ht.1
  rw [show (logArg q)^33 = (logArg q)^32*logArg q by ring]
  nlinarith only [hh]

private theorem rounded_bound (x M δ : ℝ) (hx : |x| ≤ M) (hu : M/2^53 ≤ δ) (he : 1/10^100 ≤ δ) :
    |RN x-x| ≤ δ := by
  apply round_abs x M δ hx
  · norm_num [unitRoundoff] at hu ⊢
    linarith only [hu]
  · refine (show halfSubnormal 53 1024 ≤ 1/10^100 by norm_num [halfSubnormal,zpow_neg]).trans he

private theorem abs_from_error (x y r M : ℝ) (h : |x-y| ≤ r) (hy : |y| ≤ M) : |x| ≤ M+r := by
  have hh := abs_sub_le x y 0
  simp at hh
  linarith only [hh,h,hy]

/-- Rounded denominator, division and square in the actual separate-op
    log1p packet. All errors are from FloatSpec RNE, not supplied budgets. -/
theorem rounded_log_argument (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 101/100) :
    |logT q| ≤ 35/100 ∧ |logT q-logArg q| ≤ 2/10^16 ∧
      |logT2 q| ≤ 35/100 ∧ |logT2 q-(logArg q)^2| ≤ 3/10^16 := by
  let d := RN (2+q)
  have hd : |d-(2+q)| ≤ 4/10^16 := by
    apply rounded_bound _ (301/100) _ (by rw [abs_of_nonneg (by linarith : 0 ≤ 2+q)]; linarith) <;> norm_num
  have hdpos : 199/100 ≤ d := by have hh := abs_le.mp hd; linarith
  have hdpos' : 0 < d := by linarith
  have hdiv : |q/d| ≤ 51/100 := by
    rw [abs_of_nonneg (div_nonneg h0 hdpos'.le)]
    exact (div_le_iff₀ hdpos').2 (by linarith)
  have htr : |logT q-q/d| ≤ 6/10^17 := by
    apply rounded_bound _ (51/100) _ hdiv <;> norm_num
  have herr : |q/d-logArg q| ≤ 14/10^17 := by
    unfold logArg
    have he : q/d-q/(2+q) = q*((2+q)-d)/(d*(2+q)) := by
      field_simp [show d ≠ 0 by linarith,show 2+q ≠ 0 by linarith]
    have hd' : 0 < d*(2+q) := mul_pos hdpos' (by linarith)
    rw [he,abs_div,abs_mul,abs_of_nonneg h0,abs_sub_comm (2+q) d,abs_of_pos hd']
    apply (div_le_iff₀ hd').2
    have hnum := mul_le_mul h1 hd (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 101/100)
    have hden := mul_le_mul hdpos (show (2:ℝ) ≤ 2+q by linarith) (by norm_num : (0:ℝ) ≤ 2) hdpos'.le
    linarith only [hnum,hden]
  have he : |logT q-logArg q| ≤ 2/10^16 := by
    exact (abs_sub_le _ (q/d) _).trans (by linarith only [htr,herr])
  have ht := extended_argument q h0 h1
  have ht0 : |logArg q| ≤ 34/100 := by simpa [abs_of_nonneg ht.1] using ht.2
  have hta : |logT q| ≤ 35/100 := (abs_from_error _ _ _ _ he ht0).trans (by norm_num)
  have hsq : |logT q*logT q| ≤ 13/100 := by
    rw [abs_mul]
    exact (mul_le_mul hta hta (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 35/100)).trans (by norm_num)
  have hr : |logT2 q-logT q*logT q| ≤ 2/10^17 := by
    apply rounded_bound _ (13/100) _ hsq <;> norm_num
  have he2 : |logT q*logT q-(logArg q)^2| ≤ 14/10^17 := by
    rw [show logT q*logT q-(logArg q)^2 = (logT q-logArg q)*(logT q+logArg q) by ring,abs_mul]
    have hh : |logT q+logArg q| ≤ 7/10 := (abs_add_le ..).trans (by linarith only [hta,ht0])
    exact (mul_le_mul he hh (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2/10^16)).trans (by norm_num)
  exact ⟨hta,he,(abs_from_error _ _ _ _ hr hsq).trans (by norm_num),
    (abs_sub_le _ (logT q*logT q) _).trans (by linarith only [hr,he2])⟩

/-- Relate the exact Horner schedule to the established odd-power series. -/
theorem log_horner_identity (q : ℝ) :
    2*logArg q*horner ((logArg q)^2) (coefficient logSeed).1 ((logRest.map coefficient).map Prod.fst) = logPoly q := by
  rw [log_rest_words]
  norm_num [logSeed,coefficient,horner,logPoly,Finset.sum_range_succ]
  ring

noncomputable def roundedLog (q : ℝ) : ℝ :=
  let p := roundedHorner 53 1024 (logT2 q) (coefficient logSeed).2 ((logRest.map coefficient).map Prod.snd)
  RN (RN (2*logT q)*p)

/-- Complete rounded log1p schedule in the FLT RNE model. This conservative
    absolute bound covers the actual coefficient words and both final
    multiplications; it is not a relative tail guarantee or an ISA proof. -/
theorem rounded_log_bound (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 101/100) :
    |roundedLog q-Real.log (1+q)| ≤ 1/10^14 := by
  obtain ⟨hta,hte,htta,htte⟩ := rounded_log_argument q h0 h1
  have ht := extended_argument q h0 h1
  have ht0 : |logArg q| ≤ 34/100 := by simpa [abs_of_nonneg ht.1] using ht.2
  have hsq : |(logArg q)^2| ≤ 35/100 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) ht0 2).trans (by norm_num)
  have hs := coefficient_bound logSeed.1 logSeed.2 (by decide)
  have hseed : |(coefficient logSeed).2| ≤ 2 := (abs_from_error _ _ _ _ hs.2 hs.1).trans (by norm_num)
  have hc : ∀ b ∈ logRest.map coefficient, |b.1| ≤ 1 ∧ |b.2-b.1| ≤ 1/10^15 := by
    intro b hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    have hq' : q ∈ logTable := List.mem_of_mem_take (List.mem_reverse.mp hq)
    exact coefficient_bound q.1 q.2 ((List.all_eq_true.mp log_coefficients.2) q hq')
  let p := roundedHorner 53 1024 (logT2 q) (coefficient logSeed).2 ((logRest.map coefficient).map Prod.snd)
  let p0 := horner ((logArg q)^2) (coefficient logSeed).1 ((logRest.map coefficient).map Prod.fst)
  have h := bounded_horner ((logArg q)^2) (logT2 q) (coefficient logSeed).1 (coefficient logSeed).2
    (logRest.map coefficient) hsq htta htte hseed (hs.2.trans (by norm_num)) hc
  change |p| ≤ 2 ∧ |p-p0| ≤ 4/10^15 at h
  let v := RN (2*logT q)
  have h2t : |2*logT q| ≤ 7/10 := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [hta]
  have hv : |v-2*logT q| ≤ 1/10^16 := by
    apply rounded_bound _ (7/10) _ h2t <;> norm_num
  have hv0 : |v-2*logArg q| ≤ 5/10^16 := by
    have hh : |2*logT q-2*logArg q| ≤ 4/10^16 := by
      rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      linarith only [hte]
    exact (abs_sub_le _ (2*logT q) _).trans (by linarith only [hv,hh])
  have hva : |v| ≤ 71/100 := (abs_from_error _ _ _ _ hv h2t).trans (by norm_num)
  have hm : |v*p| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hva h.1 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 71/100)).trans (by norm_num)
  have hlast : |RN (v*p)-v*p| ≤ 3/10^16 := by
    apply rounded_bound _ 2 _ hm <;> norm_num
  have hmix : |v*p-2*logArg q*p0| ≤ 4/10^15 := by
    rw [show v*p-2*logArg q*p0 = p*(v-2*logArg q)+2*logArg q*(p-p0) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have ha := mul_le_mul h.1 hv0 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    have hb := mul_le_mul (show 2*|logArg q| ≤ 68/100 by linarith only [ht0]) h.2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 68/100)
    linarith only [ha,hb]
  have htail := extended_log_tail q h0 h1
  have hid : 2*logArg q*p0 = logPoly q := log_horner_identity q
  rw [hid] at hmix
  change |RN (v*p)-Real.log (1+q)| ≤ _
  calc
    _ ≤ |RN (v*p)-v*p|+|v*p-Real.log (1+q)| := abs_sub_le _ _ _
    _ ≤ 3/10^16+(|v*p-logPoly q|+|logPoly q-Real.log (1+q)|) := add_le_add hlast (abs_sub_le _ _ _)
    _ ≤ _ := by rw [abs_sub_comm (logPoly q) (Real.log (1+q))]; linarith only [hmix,htail,ht.2]

noncomputable def roundedInv (q : ℝ) : ℝ := RN (1/RN (1+q))
noncomputable def roundedSmall (q : ℝ) : ℝ := RN (q*roundedInv q)
noncomputable def roundedCurvature (q : ℝ) : ℝ := RN (roundedSmall q*roundedInv q)

/-- Reciprocal, small score and curvature in the actual separate-op packet.
    Bounds relative to the supplied exponential word; the next theorem
    accounts for its approximation error. Curvature is the unsigned magnitude. -/
theorem rounded_score_bounds (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 101/100) :
    |roundedInv q-1/(1+q)| ≤ 6/10^16 ∧
      |roundedSmall q-q/(1+q)| ≤ 9/10^16 ∧
      |roundedCurvature q-q/(1+q)^2| ≤ 2/10^15 := by
  let d := RN (1+q)
  have hd : |d-(1+q)| ≤ 3/10^16 := by
    apply rounded_bound _ (201/100) _ (by rw [abs_of_nonneg (by linarith : 0 ≤ 1+q)]; linarith) <;> norm_num
  have hdpos : 99/100 ≤ d := by have hh := abs_le.mp hd; linarith
  have hdpos' : 0 < d := by linarith
  have hdiv : |1/d| ≤ 102/100 := by
    rw [abs_of_nonneg (div_nonneg (by norm_num) hdpos'.le)]
    exact (div_le_iff₀ hdpos').2 (by linarith)
  have hrr : |roundedInv q-1/d| ≤ 2/10^16 := by
    apply rounded_bound _ (102/100) _ hdiv <;> norm_num
  have hi : |1/d-1/(1+q)| ≤ 4/10^16 := by
    have he : 1/d-1/(1+q) = ((1+q)-d)/(d*(1+q)) := by
      field_simp [hdpos'.ne',show 1+q ≠ 0 by linarith]
    have hp : 0 < d*(1+q) := mul_pos hdpos' (by linarith)
    rw [he,abs_div,abs_of_pos hp,abs_sub_comm (1+q) d]
    apply (div_le_iff₀ hp).2
    have hden := mul_le_mul hdpos (show (1:ℝ) ≤ 1+q by linarith) (by norm_num : (0:ℝ) ≤ 1) hdpos'.le
    linarith only [hd,hden]
  have hinv : |roundedInv q-1/(1+q)| ≤ 6/10^16 := (abs_sub_le _ (1/d) _).trans (by linarith only [hrr,hi])
  have hi0 : |1/(1+q)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hia : |roundedInv q| ≤ 101/100 := (abs_from_error _ _ _ _ hinv hi0).trans (by norm_num)
  have hprod : |q*roundedInv q| ≤ 103/100 := by
    rw [abs_mul,abs_of_nonneg h0]
    exact (mul_le_mul h1 hia (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 101/100)).trans (by norm_num)
  have hsr : |roundedSmall q-q*roundedInv q| ≤ 2/10^16 := by
    apply rounded_bound _ (103/100) _ hprod <;> norm_num
  have hse : |q*roundedInv q-q/(1+q)| ≤ 7/10^16 := by
    rw [show q*roundedInv q-q/(1+q) = q*(roundedInv q-1/(1+q)) by ring,abs_mul,abs_of_nonneg h0]
    exact (mul_le_mul h1 hinv (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 101/100)).trans (by norm_num)
  have hs : |roundedSmall q-q/(1+q)| ≤ 9/10^16 := (abs_sub_le _ (q*roundedInv q) _).trans (by linarith only [hsr,hse])
  have hs0 : |q/(1+q)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hsa : |roundedSmall q| ≤ 101/100 := (abs_from_error _ _ _ _ hs hs0).trans (by norm_num)
  have hcp : |roundedSmall q*roundedInv q| ≤ 103/100 := by
    rw [abs_mul]
    exact (mul_le_mul hsa hia (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 101/100)).trans (by norm_num)
  have hcr : |roundedCurvature q-roundedSmall q*roundedInv q| ≤ 2/10^16 := by
    apply rounded_bound _ (103/100) _ hcp <;> norm_num
  have hce : |roundedSmall q*roundedInv q-q/(1+q)^2| ≤ 17/10^16 := by
    rw [show roundedSmall q*roundedInv q-q/(1+q)^2 =
      roundedSmall q*(roundedInv q-1/(1+q))+(1/(1+q))*(roundedSmall q-q/(1+q)) by
        rw [div_eq_mul_inv,← inv_pow]; ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    have hleft := mul_le_mul hsa hinv (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 101/100)
    have hright := mul_le_mul hi0 hs (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    linarith only [hleft,hright]
  exact ⟨hinv,hs,(abs_sub_le _ (roundedSmall q*roundedInv q) _).trans (by linarith only [hcr,hce])⟩

private theorem log1p_one_sided (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ a) :
    Real.log (1+a)-Real.log (1+b) ≤ a-b := by
  have ha' : 0 < 1+a := by linarith
  have hb' : 0 < 1+b := by linarith
  rw [← Real.log_div ha'.ne' hb'.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans ?_
  rw [show (1+a)/(1+b)-1 = (a-b)/(1+b) by field_simp [hb'.ne']; ring]
  exact (div_le_iff₀ hb').2 (by nlinarith [mul_nonneg (sub_nonneg.mpr h) hb])

theorem log1p_lipschitz (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.log (1+a)-Real.log (1+b)| ≤ |a-b| := by
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith : 1+b ≤ 1+a)))]
    exact log1p_one_sided a b ha hb h
  · rw [abs_sub_comm (Real.log (1+a)) (Real.log (1+b)),abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith : 1+a ≤ 1+b)))]
    exact log1p_one_sided b a hb ha h

/-- Complete composition with a nonnegative exponential approximation.
    Substitute the error from exp_packet_bound for E. The remaining
    proof obligation is the admitted native word/ISA correspondence. -/
theorem packet_errors (q qh E : ℝ) (h0 : 0 ≤ q) (hh0 : 0 ≤ qh)
    (hh1 : qh ≤ 101/100) (he : |qh-q| ≤ E) :
    |roundedLog qh-Real.log (1+q)| ≤ 1/10^14+E ∧
    |roundedInv qh-1/(1+q)| ≤ 6/10^16+E ∧
    |roundedSmall qh-q/(1+q)| ≤ 9/10^16+E ∧
    |roundedCurvature qh-q/(1+q)^2| ≤ 2/10^15+2*E := by
  obtain ⟨hi,hs,hc⟩ := rounded_score_bounds qh hh0 hh1
  refine ⟨(abs_sub_le _ (Real.log (1+qh)) _).trans (add_le_add (rounded_log_bound qh hh0 hh1) ((log1p_lipschitz qh q hh0 h0).trans he)),
    (abs_sub_le _ (1/(1+qh)) _).trans (add_le_add hi ((large_score_lipschitz qh q hh0 h0).trans he)),
    (abs_sub_le _ (qh/(1+qh)) _).trans (add_le_add hs ((small_score_lipschitz qh q hh0 h0).trans he)),
    (abs_sub_le _ (qh/(1+qh)^2) _).trans (add_le_add hc ((curvature_lipschitz qh q hh0 h0).trans (mul_le_mul_of_nonneg_left he (by norm_num))))⟩

end AxiomADResearch.FloatSpecLogitPacket
