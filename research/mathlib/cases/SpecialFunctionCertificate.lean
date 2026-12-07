import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AxiomADResearch.SpecialFunctionCertificate
open scoped BigOperators

/-- Independent exact rational series, not the native libm approximation.
    A certificate can be evaluated without trusting floating arithmetic. -/
def expApprox (x : ℚ) (n : Nat) : ℚ :=
  ∑ i ∈ Finset.range n, x^i / (i.factorial : ℚ)

def expRadius (x : ℚ) (n : Nat) : ℚ :=
  |x|^n * ((n+1 : ℚ)/((n.factorial : ℚ)*n))

theorem exp_error (x : ℚ) (n : Nat) (hx : |x| ≤ 1) (hn : 0 < n) :
    |Real.exp (x : ℝ) - (expApprox x n : ℝ)| ≤ (expRadius x n : ℝ) := by
  have h : |(x : ℝ)| ≤ 1 := by exact_mod_cast hx
  simp only [expApprox,expRadius]
  push_cast
  simpa only [Nat.cast_succ] using Real.exp_bound h hn

/-- The transformation (x-1)/(x+1) reduces every positive rational log
    argument to the convergent odd-power series on (-1,1). -/
def logArg (x : ℚ) : ℚ := (x-1)/(x+1)

def logApprox (x : ℚ) (n : Nat) : ℚ :=
  2 * ∑ i ∈ Finset.range n, (logArg x)^(2*i+1)/(2*(i : ℚ)+1)

def logRadius (x : ℚ) (n : Nat) : ℚ :=
  2*|logArg x|^(2*n+1)/(1-(logArg x)^2)

theorem log_argument (x : ℝ) (hx : 0 < x) : |(x-1)/(x+1)| < 1 := by
  apply abs_lt.mpr
  constructor
  · rw [lt_div_iff₀ (by positivity : 0 < x+1)]; linarith
  · rw [div_lt_iff₀ (by positivity : 0 < x+1)]; linarith

theorem log_ratio (x : ℝ) (hx : 0 < x) :
    (1+(x-1)/(x+1))/(1-(x-1)/(x+1)) = x := by
  have h : x+1 ≠ 0 := by positivity
  have he : 1-(x-1)/(x+1) = 2/(x+1) := by field_simp; ring
  rw [he]
  field_simp
  ring

theorem log_error (x : ℚ) (n : Nat) (hx : 0 < x) :
    |Real.log (x : ℝ) - (logApprox x n : ℝ)| ≤ (logRadius x n : ℝ) := by
  have hp : 0 < (x : ℝ) := by exact_mod_cast hx
  let t : ℝ := ((x : ℝ)-1)/((x : ℝ)+1)
  have ht : |t| < 1 := log_argument _ hp
  have h := Real.sum_range_sub_log_div_le ht n
  rw [show (1+t)/(1-t) = (x : ℝ) from log_ratio _ hp] at h
  have h2 := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
  have he : (logApprox x n : ℝ) = 2*∑ i ∈ Finset.range n, t^(2*i+1)/(2*(i : ℝ)+1) := by
    simp only [logApprox,logArg]
    push_cast
    rfl
  have hr : (logRadius x n : ℝ) = 2* (|t|^(2*n+1)/(1-t^2)) := by
    simp only [logRadius,logArg]
    push_cast
    ring
  rw [he,hr]
  have he2 : Real.log (x : ℝ) - 2*(∑ i ∈ Finset.range n, t^(2*i+1)/(2*(i : ℝ)+1)) =
      2*(1/2*Real.log (x : ℝ) - ∑ i ∈ Finset.range n, t^(2*i+1)/(2*(i : ℝ)+1)) := by ring
  rw [he2,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  convert h2 using 1

/-- Checked rational admission of a native result. Includes the discrepancy
    from the independent series and its analytic truncation bound. -/
def accept (reported approximation radius tol : ℚ) : Bool :=
  decide (|reported-approximation|+radius ≤ tol)

theorem accept_sound (reported approximation radius tol : ℚ) (exact : ℝ)
    (he : |exact-(approximation : ℝ)| ≤ (radius : ℝ))
    (h : accept reported approximation radius tol = true) :
    |(reported : ℝ)-exact| ≤ (tol : ℝ) := by
  have hq : |reported-approximation|+radius ≤ tol := by simpa [accept] using h
  have hr : |(reported : ℝ)-(approximation : ℝ)|+(radius : ℝ) ≤ (tol : ℝ) := by exact_mod_cast hq
  calc
    _ ≤ |(reported : ℝ)-(approximation : ℝ)|+|(approximation : ℝ)-exact| := abs_sub_le _ _ _
    _ ≤ _ := by rw [abs_sub_comm (approximation : ℝ) exact]; exact (add_le_add le_rfl he).trans hr

theorem exp_accept (x reported tol : ℚ) (n : Nat) (hx : |x| ≤ 1) (hn : 0 < n)
    (h : accept reported (expApprox x n) (expRadius x n) tol = true) :
    |(reported : ℝ)-Real.exp (x : ℝ)| ≤ (tol : ℝ) :=
  accept_sound _ _ _ _ _ (exp_error x n hx hn) h

theorem log_accept (x reported tol : ℚ) (n : Nat) (hx : 0 < x)
    (h : accept reported (logApprox x n) (logRadius x n) tol = true) :
    |(reported : ℝ)-Real.log (x : ℝ)| ≤ (tol : ℝ) :=
  accept_sound _ _ _ _ _ (log_error x n hx) h

/-- Range reduction for log1p without a rounded intermediate 1+x. -/
theorem log1p_accept (x reported tol : ℚ) (n : Nat) (hx : -1 < x)
    (h : accept reported (logApprox (1+x) n) (logRadius (1+x) n) tol = true) :
    |(reported : ℝ)-Real.log (1+(x : ℝ))| ≤ (tol : ℝ) := by
  have hp : 0 < 1+x := by linarith
  simpa only [Rat.cast_add,Rat.cast_one] using log_accept (1+x) reported tol n hp h

end AxiomADResearch.SpecialFunctionCertificate

open AxiomADResearch.SpecialFunctionCertificate in
#eval show IO Unit from do
  let expReport : ℚ := 1648721270700128 / 1000000000000000
  let logReport : ℚ := 6931471805599453 / 10000000000000000
  let tol : ℚ := 1/10^14
  unless accept expReport (expApprox (1/2) 20) (expRadius (1/2) 20) tol &&
      accept logReport (logApprox 2 20) (logRadius 2 20) tol &&
      !(accept 1 (logApprox 2 20) (logRadius 2 20) tol) do
    throw (IO.userError "special function certificate fixture")
  IO.println "PASS rational exp/log certificate and invalid result fixture"
