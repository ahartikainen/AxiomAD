import CertifiedBisection
import Mathlib.Analysis.SpecificLimits.Basic

namespace AxiomADResearch.AdaptiveCertificates
open BinaryRangeReduction SpecialFunctionCertificate CertifiedBisection
open Filter Set
open scoped Topology

/-- Finite budget, no guessed convergence and no tolerance relaxation. Every
    accepted result carries its exact iteration index. -/
def seek {α : Type} (eval : ℕ → Option α) (accept : α → Bool) : ℕ → Option (ℕ × α)
  | 0 => (eval 0).bind fun a => if accept a then some (0,a) else none
  | n+1 => (seek eval accept n).orElse fun _ =>
      (eval (n+1)).bind fun a => if accept a then some (n+1,a) else none

theorem seek_sound {α : Type} (eval : ℕ → Option α) (accept : α → Bool)
    (budget n : ℕ) (a : α) (h : seek eval accept budget = some (n,a)) :
    n ≤ budget ∧ eval n = some a ∧ accept a = true := by
  induction budget with
  | zero =>
    simp only [seek, Option.bind_eq_some_iff] at h
    obtain ⟨v,hv,h⟩ := h
    split at h
    next ha =>
      cases h
      exact ⟨le_rfl,hv,ha⟩
    next _ => contradiction
  | succ k ih =>
    simp only [seek] at h
    cases he : seek eval accept k with
    | some v =>
      rw [he] at h
      simp at h
      subst v
      obtain ⟨hn,hv,ha⟩ := ih he
      exact ⟨hn.trans (Nat.le_succ k),hv,ha⟩
    | none =>
      rw [he] at h
      simp only [Option.orElse_none, Option.bind_eq_some_iff] at h
      obtain ⟨v,hv,h⟩ := h
      split at h
      next ha =>
        cases h
        exact ⟨le_rfl,hv,ha⟩
      next _ => contradiction

theorem seek_complete {α : Type} (eval : ℕ → Option α) (accept : α → Bool)
    (budget n : ℕ) (a : α) (hn : n ≤ budget) (hv : eval n = some a) (ha : accept a = true) :
    ∃ r, seek eval accept budget = some r := by
  induction budget with
  | zero =>
    have he : n = 0 := by omega
    subst n
    exact ⟨(0,a),by simp [seek,hv,ha]⟩
  | succ k ih =>
    by_cases h : n ≤ k
    · obtain ⟨r,hr⟩ := ih h
      exact ⟨r,by simp [seek,hr]⟩
    · have he : n = k+1 := by omega
      subst n
      cases hs : seek eval accept k with
      | none => exact ⟨(k+1,a),by simp [seek,hs,hv,ha]⟩
      | some r => exact ⟨r,by simp [seek,hs]⟩

theorem seek_persistent {α : Type} (eval : ℕ → Option α) (accept : α → Bool)
    (n m : ℕ) (h : n ≤ m) (r : ℕ × α) (hr : seek eval accept n = some r) :
    seek eval accept m = some r := by
  induction m with
  | zero => simpa [show n = 0 by omega] using hr
  | succ k ih =>
    by_cases hn : n ≤ k
    · simp [seek,ih hn]
    · have he : n = k+1 := by omega
      simpa only [he] using hr

def narrow (tol : ℚ) (b : Bounds) : Bool := decide (0 ≤ width b ∧ width b ≤ tol)

def center (b : Bounds) : ℚ := (b.lo+b.hi)/2

theorem width_nonneg (b : Bounds) (x : ℝ) (h : b.encloses x) : 0 ≤ width b := by
  have he : (b.lo:ℝ) ≤ b.hi := h.1.trans h.2
  unfold width
  exact sub_nonneg.mpr (by exact_mod_cast he)

theorem narrow_sound (tol : ℚ) (b : Bounds) (x : ℝ) (h : b.encloses x)
    (hn : narrow tol b = true) : |(center b:ℝ)-x| ≤ (tol:ℝ)/2 := by
  have hw : width b ≤ tol := (of_decide_eq_true hn).2
  unfold width at hw
  have hw' : (b.hi:ℝ)-b.lo ≤ tol := by exact_mod_cast hw
  unfold center
  push_cast
  exact abs_le.mpr ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩

theorem adaptive_sound (eval : ℕ → Option Bounds) (x : ℝ) (tol : ℚ)
    (sound : ∀ n b, eval n = some b → b.encloses x) (budget n : ℕ) (b : Bounds)
    (h : seek eval (narrow tol) budget = some (n,b)) :
    b.encloses x ∧ |(center b:ℝ)-x| ≤ (tol:ℝ)/2 := by
  obtain ⟨_,he,ha⟩ := seek_sound _ _ _ _ _ h
  exact ⟨sound _ _ he,narrow_sound _ _ _ (sound _ _ he) ha⟩

theorem adaptive_complete (eval : ℕ → Option Bounds) (x : ℝ) (tol : ℚ)
    (sound : ∀ n b, eval n = some b → b.encloses x)
    (converges : ∀ e : ℚ, 0 < e → ∃ n b, eval n = some b ∧ width b ≤ e)
    (ht : 0 < tol) : ∃ budget n b, seek eval (narrow tol) budget = some (n,b) := by
  obtain ⟨n,b,hb,hw⟩ := converges tol ht
  have ha : narrow tol b = true := by
    unfold narrow
    exact decide_eq_true ⟨width_nonneg _ _ (sound n b hb),hw⟩
  obtain ⟨⟨k,c⟩,hc⟩ := seek_complete eval (narrow tol) n n b le_rfl hb ha
  exact ⟨n,k,c,hc⟩

/-- The uniform mantissa bound of round 18 tends to zero. This supplies
    actual convergence, not just soundness on acceptance. -/
theorem log_width_bound (x : ℚ) (n : ℕ) (hx : 0 < x) :
    width (logReduced x (logIndex x) n) ≤
      (2*(|(logIndex x:ℚ)|+1)*(9/4))*(1/3:ℚ)^(2*n+1) := by
  have hm := mantissa_range x hx
  have h1 := log_radius_uniform 2 n (by norm_num)
  have h2 := log_radius_uniform (mantissa x (logIndex x)) n hm
  unfold width logReduced Bounds.around
  dsimp
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (logIndex x:ℚ))
  linarith

theorem log_width_converges (x : ℚ) (hx : 0 < x) (tol : ℚ) (ht : 0 < tol) :
    ∃ n b, logAuto x n = some b ∧ width b ≤ tol := by
  let c : ℚ := 2*(|(logIndex x:ℚ)|+1)*(9/4)
  have hp : Tendsto (fun n : ℕ => (1/3:ℚ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hq : Tendsto (fun n : ℕ => (1/3:ℚ)^(2*n+1)) atTop (𝓝 0) :=
    hp.comp (tendsto_atTop_atTop.mpr fun k => ⟨k,fun n hn => by omega⟩)
  have hr : Tendsto (fun n : ℕ => c*(1/3:ℚ)^(2*n+1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hq.const_mul c
  obtain ⟨n,hn⟩ := (hr.eventually (Iio_mem_nhds ht)).exists
  refine ⟨n,logReduced x (logIndex x) n,by simp [logAuto,hx],?_⟩
  exact (log_width_bound x n hx).trans (show c*(1/3:ℚ)^(2*n+1) ≤ tol from hn.le)

def logAdaptive (x tol : ℚ) (budget : ℕ) : Option (ℕ × Bounds) :=
  seek (logAuto x) (narrow tol) budget

theorem log_adaptive_sound (x tol : ℚ) (budget n : ℕ) (b : Bounds)
    (h : logAdaptive x tol budget = some (n,b)) :
    0 < x ∧ b.encloses (Real.log x) ∧ |(center b:ℝ)-Real.log x| ≤ (tol:ℝ)/2 := by
  obtain ⟨_,hv,ha⟩ := seek_sound _ _ _ _ _ h
  obtain ⟨hx,he⟩ := log_auto_sound _ _ _ hv
  exact ⟨hx,he,narrow_sound _ _ _ he ha⟩

theorem log_adaptive_eventual (x tol : ℚ) (hx : 0 < x) (ht : 0 < tol) :
    ∃ budget n b, logAdaptive x tol budget = some (n,b) :=
  adaptive_complete (logAuto x) (Real.log x) tol
    (fun n b h => (log_auto_sound x n b h).2) (fun e he => log_width_converges x hx e he) ht

theorem sqrt_width_converges (x : ℚ) (hx : 0 ≤ x) (tol : ℚ) (ht : 0 < tol) :
    ∃ n b, sqrtAuto x n = some b ∧ width b ≤ tol := by
  have hp : Tendsto (fun n : ℕ => (1/2:ℚ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hr : Tendsto (fun n : ℕ => max 1 x*(1/2:ℚ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hp.const_mul (max 1 x)
  obtain ⟨n,hn⟩ := (hr.eventually (Iio_mem_nhds ht)).exists
  obtain ⟨b,hb⟩ := sqrt_auto_total x hx n
  refine ⟨n,b,hb,?_⟩
  rw [(sqrt_auto_sound x n b hb).2.2]
  have he : max 1 x / 2^n = max 1 x*(1/2:ℚ)^n := by rw [div_pow,one_pow,div_eq_mul_inv,one_div]
  rw [he]
  exact hn.le

def sqrtAdaptive (x tol : ℚ) (budget : ℕ) : Option (ℕ × Bounds) :=
  seek (sqrtAuto x) (narrow tol) budget

theorem sqrt_adaptive_sound (x tol : ℚ) (budget n : ℕ) (b : Bounds)
    (h : sqrtAdaptive x tol budget = some (n,b)) :
    0 ≤ x ∧ b.encloses (Real.sqrt x) ∧ |(center b:ℝ)-Real.sqrt x| ≤ (tol:ℝ)/2 := by
  obtain ⟨_,hv,ha⟩ := seek_sound _ _ _ _ _ h
  obtain ⟨hx,he,_⟩ := sqrt_auto_sound _ _ _ hv
  exact ⟨hx,he,narrow_sound _ _ _ he ha⟩

theorem sqrt_adaptive_eventual (x tol : ℚ) (hx : 0 ≤ x) (ht : 0 < tol) :
    ∃ budget n b, sqrtAdaptive x tol budget = some (n,b) :=
  adaptive_complete (sqrtAuto x) (Real.sqrt x) tol
    (fun n b h => (sqrt_auto_sound x n b h).2.1) (fun e he => sqrt_width_converges x hx e he) ht

end AxiomADResearch.AdaptiveCertificates
