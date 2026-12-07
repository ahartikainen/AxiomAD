module
public import BesselSeriesCertificates
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public noncomputable section

namespace AxiomADResearch.BesselArgumentJets
open BesselSeriesCertificates Filter Set
open scoped Topology BigOperators
set_option maxHeartbeats 600000

def baseTerm (n k : ℕ) (z : ℝ) : ℝ := z^k/((k.factorial:ℝ)*((n+k).factorial:ℝ))
def base (n : ℕ) (z : ℝ) : ℝ := ∑' k, baseTerm n k z

theorem base_term_bound (n k : ℕ) (z r : ℝ) (hz : |z| ≤ r) :
    |baseTerm n k z| ≤ r^k/(k.factorial:ℝ) := by
  have hpos : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hp : (1:ℝ) ≤ (n+k).factorial := by exact_mod_cast Nat.factorial_pos (n+k)
  have hd : (0:ℝ) < (k.factorial:ℝ)*((n+k).factorial:ℝ) := by positivity
  rw [baseTerm,abs_div,abs_pow,abs_of_pos hd]
  calc
    _ ≤ r^k/((k.factorial:ℝ)*((n+k).factorial:ℝ)) := div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg z) hz _) hd.le
    _ ≤ _ := div_le_div_of_nonneg_left (pow_nonneg ((abs_nonneg z).trans hz) _) hpos (by nlinarith [mul_le_mul_of_nonneg_left hp hpos.le])

theorem base_summable (n : ℕ) (z : ℝ) : Summable (fun k => baseTerm n k z) := by
  apply Summable.of_norm_bounded (Real.summable_pow_div_factorial |z|)
  intro k
  rw [Real.norm_eq_abs]
  exact base_term_bound _ _ _ _ le_rfl

theorem base_term_derivative (n k : ℕ) (z : ℝ) :
    HasDerivAt (baseTerm n (k+1)) (baseTerm (n+1) k z) z := by
  have hd := ((hasDerivAt_id z).pow (k+1)).div_const (((k+1).factorial:ℝ)*((n+(k+1)).factorial:ℝ))
  convert hd using 1
  · rfl
  · unfold baseTerm
    rw [show n+1+k = n+(k+1) by omega,Nat.factorial_succ]
    push_cast
    simp only [id_eq,mul_one]
    field_simp [show (k:ℝ)+1 ≠ 0 by positivity]

theorem base_derivative (n : ℕ) (z : ℝ) : HasDerivAt (base n) (base (n+1) z) z := by
  let r := |z|+1
  have hr : 0 < r := by dsimp [r]; positivity
  have hz : z ∈ Ioo (-r) r := abs_lt.mp (by dsimp [r]; linarith)
  have hz0 : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith,hr⟩
  have hs := Real.summable_pow_div_factorial r
  have hg (k : ℕ) (x : ℝ) (_ : x ∈ Ioo (-r) r) := base_term_derivative n k x
  have hm (k : ℕ) (x : ℝ) (hx : x ∈ Ioo (-r) r) : ‖baseTerm (n+1) k x‖ ≤ r^k/(k.factorial:ℝ) := by
    rw [Real.norm_eq_abs]
    exact base_term_bound _ _ _ _ (abs_le.mpr ⟨hx.1.le,hx.2.le⟩)
  have hsum : Summable (fun k => baseTerm n (k+1) 0) := (summable_nat_add_iff 1).2 (base_summable n 0)
  have hd := hasDerivAt_tsum_of_isPreconnected hs isOpen_Ioo isPreconnected_Ioo hg hm hz0 hsum hz
  have hfull := hd.const_add (1/(n.factorial:ℝ))
  unfold base
  apply hfull.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro x
  have he := (base_summable n x).sum_add_tsum_nat_add 1
  simpa [baseTerm] using he.symm

theorem base_second_derivative (n : ℕ) (z : ℝ) : HasDerivAt (deriv (base n)) (base (n+2) z) z := by
  apply (base_derivative (n+1) z).congr_of_eventuallyEq
  exact Eventually.of_forall fun x => (base_derivative n x).deriv

def p (n : ℕ) (x : ℝ) : ℝ := (x/2)^n
def p1 (n : ℕ) (x : ℝ) : ℝ := (n:ℝ)*(x/2)^(n-1)/2
def p2 (n : ℕ) (x : ℝ) : ℝ := (n:ℝ)*((n-1:ℕ):ℝ)*(x/2)^(n-2)/4
def u (s x : ℝ) : ℝ := s*(x/2)^2

theorem p_derivative (n : ℕ) (x : ℝ) : HasDerivAt (p n) (p1 n x) x := by
  have hd := ((hasDerivAt_id x).div_const 2).pow n
  convert hd using 1
  · rfl
  · simp [p1,id_eq,div_eq_mul_inv]

theorem p1_derivative (n : ℕ) (x : ℝ) : HasDerivAt (p1 n) (p2 n x) x := by
  have hd := ((((hasDerivAt_id x).div_const 2).pow (n-1)).const_mul (n:ℝ)).div_const 2
  convert hd using 1
  · rfl
  · simp only [p2,id_eq,show n-1-1 = n-2 by omega]
    ring

theorem u_derivative (s x : ℝ) : HasDerivAt (u s) (s*x/2) x := by
  have hd := (((hasDerivAt_id x).div_const 2).pow 2).const_mul s
  convert hd using 1
  · rfl
  · simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring

theorem value_eq_base (s x : ℝ) (n : ℕ) : value s n x = p n x * base n (u s x) := by
  unfold value base
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [term_closed]
  unfold p u baseTerm
  ring

def score (s : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  p1 n x * base n (u s x) + p n x * base (n+1) (u s x) * (s*x/2)

def curvature (s : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  p2 n x * base n (u s x) + 2*p1 n x*base (n+1) (u s x)*(s*x/2) +
  p n x*(base (n+2) (u s x)*(s*x/2)^2 + base (n+1) (u s x)*(s/2))

/-- Valid at x=0 as well: no division by the argument or order is used. -/
theorem value_derivative (s : ℝ) (n : ℕ) (x : ℝ) : HasDerivAt (value s n) (score s n x) x := by
  have hd := (p_derivative n x).mul ((base_derivative n (u s x)).comp x (u_derivative s x))
  convert hd using 1
  · ext t
    exact value_eq_base s t n
  · unfold score
    simp only [Function.comp_apply]
    ring

theorem value_second_derivative (s : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (value s n)) (curvature s n x) x := by
  have hd := ((p1_derivative n x).mul ((base_derivative n (u s x)).comp x (u_derivative s x))).add
    (((p_derivative n x).mul ((base_derivative (n+1) (u s x)).comp x (u_derivative s x))).mul
      (((hasDerivAt_id x).const_mul s).div_const 2))
  have he : deriv (value s n) = score s n := funext fun t => (value_derivative s n t).deriv
  rw [he]
  convert hd using 1
  · rfl
  · unfold curvature
    simp only [Pi.mul_apply,Function.comp_apply,id_eq,mul_one]
    ring

end AxiomADResearch.BesselArgumentJets
