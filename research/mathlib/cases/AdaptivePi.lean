module
public import RationalQuadrature
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace AxiomADResearch.AdaptivePi
open Filter Set RationalQuadrature
open scoped BigOperators Topology
set_option maxHeartbeats 600000

/-- Generic tail bound: each omitted coefficient is dominated by a geometric
    sequence. Used for arctangent, sine, cosine and the Machin constant. -/
theorem geometric_tail (f : ℕ → ℝ) (s c q : ℝ) (n : ℕ) (hf : HasSum f s)
    (_hc : 0 ≤ c) (hq : 0 ≤ q) (hq1 : q < 1)
    (hb : ∀ i : ℕ, |f (i+n)| ≤ c*q^i) :
    |s-∑ i ∈ Finset.range n, f i| ≤ c/(1-q) := by
  have hg := (hasSum_geometric_of_lt_one hq hq1).mul_left c
  have ht := hf.summable.sum_add_tsum_nat_add n
  rw [hf.tsum_eq] at ht
  have ht' : s - ∑ i ∈ Finset.range n, f i = ∑' i : ℕ, f (i+n) := by linarith
  rw [ht']
  have hs : Summable (fun i : ℕ => ‖f (i+n)‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hg.summable
    intro i
    simpa [Real.norm_eq_abs] using hb i
  calc
    _ ≤ ∑' i : ℕ, ‖f (i+n)‖ := by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
    _ ≤ ∑' i : ℕ, c*q^i := hs.tsum_le_tsum (fun i => by simpa [Real.norm_eq_abs] using hb i) hg.summable
    _ = _ := by rw [hg.tsum_eq]; ring

def atanApprox (x : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (-1)^i*x^(2*i+1)/(2*(i : ℚ)+1)

def oddRadius (x : ℚ) (n : ℕ) : ℚ := |x|^(2*n+1)/(1-x^2)

theorem atan_error (x : ℚ) (n : ℕ) (hx : |x| < 1) :
    |Real.arctan (x : ℝ) - (atanApprox x n : ℝ)| ≤ (oddRadius x n : ℝ) := by
  have hx' : |(x : ℝ)| < 1 := by exact_mod_cast hx
  have hq : (x : ℝ)^2 < 1 := by nlinarith [sq_abs (x : ℝ),abs_nonneg (x : ℝ)]
  have h := geometric_tail (fun i : ℕ => (-1)^i*(x : ℝ)^(2*i+1)/(↑(2*i+1) : ℝ))
    (Real.arctan (x : ℝ)) (|(x : ℝ)|^(2*n+1)) ((x : ℝ)^2) n
    (Real.hasSum_arctan (x := (x : ℝ)) (by rw [Real.norm_eq_abs]; exact hx')) (by positivity) (sq_nonneg _) hq
  specialize h (fun i => by
    rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (↑(2*(i+n)+1) : ℝ))]
    calc
      _ ≤ |(x : ℝ)|^(2*(i+n)+1) := div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ 2*(i+n)+1 by omega))
      _ = _ := by rw [show 2*(i+n)+1 = (2*n+1)+2*i by omega,pow_add,pow_mul,sq_abs])
  unfold atanApprox oddRadius
  push_cast
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one, Nat.cast_ofNat] using h

/-- Machin's identity makes the precision of pi a caller-selected parameter.
    No fixed binary64 pi constant is trusted for huge-argument reductions. -/
def piApprox (n : ℕ) : ℚ := 16*atanApprox (1/5) n-4*atanApprox (1/239) n

def piRadius (n : ℕ) : ℚ := 16*oddRadius (1/5) n+4*oddRadius (1/239) n

theorem pi_error (n : ℕ) : |Real.pi-(piApprox n : ℝ)| ≤ (piRadius n : ℝ) := by
  have h1 := atan_error (1/5) n (by norm_num)
  have h2 := atan_error (1/239) n (by norm_num)
  have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have hp : Real.pi = 16*Real.arctan (1/5)-4*Real.arctan (1/239) := by
    rw [one_div,one_div]
    linarith only [hm]
  unfold piApprox piRadius
  push_cast at h1 h2 ⊢
  rw [hp,show 16*Real.arctan (1/5)-4*Real.arctan (1/239) - (16*(atanApprox (1/5) n : ℝ)-4*(atanApprox (1/239) n : ℝ)) =
    16*(Real.arctan (1/5)-(atanApprox (1/5) n : ℝ)) - 4*(Real.arctan (1/239)-(atanApprox (1/239) n : ℝ)) by ring]
  calc
    _ ≤ |16*(Real.arctan (1/5)-(atanApprox (1/5) n : ℝ))|+|4*(Real.arctan (1/239)-(atanApprox (1/239) n : ℝ))| := abs_sub _ _
    _ ≤ _ := by rw [abs_mul,abs_mul]; norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16),abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]; exact add_le_add (by gcongr) (by gcongr)


def enclosure (n : ℕ) : Interval := ⟨piApprox n-piRadius n,piApprox n+piRadius n⟩

theorem enclosure_sound (n : ℕ) : Encloses (enclosure n) Real.pi := by
  have h := abs_le.mp (pi_error n)
  unfold enclosure Encloses
  push_cast
  constructor <;> linarith [h.1,h.2]

theorem odd_radius_limit (x : ℚ) (hx : |x| < 1) :
    Tendsto (fun n => (oddRadius x n:ℝ)) atTop (𝓝 0) := by
  have hx' : |(x:ℝ)| < 1 := by exact_mod_cast hx
  have hq : (x:ℝ)^2 < 1 := by nlinarith [sq_abs (x:ℝ),abs_nonneg (x:ℝ)]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg (x:ℝ)) hq).mul_const (|(x:ℝ)|/(1-(x:ℝ)^2))
  simp only [zero_mul] at h
  convert h using 1
  funext n
  unfold oddRadius
  push_cast
  rw [pow_add,pow_one,pow_mul,sq_abs]
  ring

theorem radius_limit : Tendsto (fun n => (piRadius n:ℝ)) atTop (𝓝 0) := by
  have h := ((odd_radius_limit (1/5) (by norm_num)).const_mul (16:ℝ)).add ((odd_radius_limit (1/239) (by norm_num)).const_mul (4:ℝ))
  simpa [piRadius] using h

theorem width_limit : Tendsto (fun n => (((enclosure n).hi-(enclosure n).lo:ℚ):ℝ)) atTop (𝓝 0) := by
  have h := radius_limit.const_mul (2:ℝ)
  rw [mul_zero] at h
  convert h using 1
  funext n
  unfold enclosure
  push_cast
  ring

theorem eventual_precision (tol : ℚ) (ht : 0 < tol) :
    ∀ᶠ n in atTop, (enclosure n).hi-(enclosure n).lo < tol := by
  have ht' : (0:ℝ) < tol := by exact_mod_cast ht
  filter_upwards [width_limit.eventually (Iio_mem_nhds ht')] with n hn
  exact_mod_cast hn

end AxiomADResearch.AdaptivePi
