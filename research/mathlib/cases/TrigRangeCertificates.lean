import SignedIntervalCertificates
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace AxiomADResearch.TrigRangeCertificates
open Real Filter
open scoped BigOperators Topology
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates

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

/-- A small-argument certificate uses the full Taylor series; the crude
    geometric majorant is sufficient because we divide the argument by 8. -/
def sinApprox (x : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (-1)^i*x^(2*i+1)/((2*i+1).factorial : ℚ)

def cosApprox (x : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (-1)^i*x^(2*i)/((2*i).factorial : ℚ)

def evenRadius (x : ℚ) (n : ℕ) : ℚ := |x|^(2*n)/(1-x^2)

theorem sin_error (x : ℚ) (n : ℕ) (hx : |x| < 1) :
    |Real.sin (x : ℝ)-(sinApprox x n : ℝ)| ≤ (oddRadius x n : ℝ) := by
  have hx' : |(x : ℝ)| < 1 := by exact_mod_cast hx
  have hq : (x : ℝ)^2 < 1 := by nlinarith [sq_abs (x : ℝ),abs_nonneg (x : ℝ)]
  have h := geometric_tail _ _ (|(x : ℝ)|^(2*n+1)) ((x : ℝ)^2) n (Real.hasSum_sin (x : ℝ)) (by positivity) (sq_nonneg _) hq
  specialize h (fun i => by
    rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (↑(2*(i+n)+1).factorial : ℝ))]
    calc
      _ ≤ |(x : ℝ)|^(2*(i+n)+1) := div_le_self (by positivity) (by exact_mod_cast (Nat.factorial_pos _))
      _ = _ := by rw [show 2*(i+n)+1 = (2*n+1)+2*i by omega,pow_add,pow_mul,sq_abs])
  unfold sinApprox oddRadius
  push_cast
  exact h

theorem cos_error (x : ℚ) (n : ℕ) (hx : |x| < 1) :
    |Real.cos (x : ℝ)-(cosApprox x n : ℝ)| ≤ (evenRadius x n : ℝ) := by
  have hx' : |(x : ℝ)| < 1 := by exact_mod_cast hx
  have hq : (x : ℝ)^2 < 1 := by nlinarith [sq_abs (x : ℝ),abs_nonneg (x : ℝ)]
  have h := geometric_tail _ _ (|(x : ℝ)|^(2*n)) ((x : ℝ)^2) n (Real.hasSum_cos (x : ℝ)) (by positivity) (sq_nonneg _) hq
  specialize h (fun i => by
    rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (↑(2*(i+n)).factorial : ℝ))]
    calc
      _ ≤ |(x : ℝ)|^(2*(i+n)) := div_le_self (by positivity) (by exact_mod_cast (Nat.factorial_pos _))
      _ = _ := by rw [show 2*(i+n) = 2*n+2*i by omega,pow_add,show |(x : ℝ)|^(2*i) = ((x : ℝ)^2)^i by rw [pow_mul,sq_abs]])
  unfold cosApprox evenRadius
  push_cast
  exact h

def piBounds (n : ℕ) : Bounds := Bounds.around (piApprox n) (piRadius n)

theorem pi_bounds_sound (n : ℕ) : (piBounds n).encloses Real.pi :=
  BinaryRangeReduction.around_sound _ _ _ (pi_error n)

def quarterIndex (x : ℚ) (p : ℕ) : ℤ := ⌊2*x/piApprox p+1/2⌋
def quarterResidual (x : ℚ) (k : ℤ) (p : ℕ) : ℚ := x-(k : ℚ)*piApprox p/2
def quarterError (k : ℤ) (p : ℕ) : ℚ := |(k : ℚ)| * piRadius p/2

theorem quarter_error (x : ℚ) (k : ℤ) (p : ℕ) :
    |(x : ℝ)-(k : ℝ)*Real.pi/2-(quarterResidual x k p : ℝ)| ≤ (quarterError k p : ℝ) := by
  unfold quarterResidual quarterError
  push_cast
  rw [show (x : ℝ)-(k : ℝ)*Real.pi/2-((x : ℝ)-(k : ℝ)*(piApprox p : ℝ)/2) =
    -(k : ℝ)*(Real.pi-(piApprox p : ℝ))/2 by ring,abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pi_error p) (abs_nonneg _)) (by norm_num)

def quarterSin (k : ℤ) (s c : Bounds) : Bounds :=
  if k%4=0 then s else if k%4=1 then c else if k%4=2 then neg s else neg c

def quarterCos (k : ℤ) (s c : Bounds) : Bounds :=
  if k%4=0 then c else if k%4=1 then neg s else if k%4=2 then neg c else s

theorem quarter_decomposition (x : ℝ) (k : ℤ) :
    x = (x-(k : ℝ)*Real.pi/2)+(↑(k%4) : ℝ)*Real.pi/2+(↑(k/4) : ℝ)*(2*Real.pi) := by
  have hk : k = k%4+4*(k/4) := by omega
  have hkr : (k : ℝ) = (↑(k%4) : ℝ)+4*(↑(k/4) : ℝ) := by exact_mod_cast hk
  linear_combination (Real.pi/2)*hkr

theorem quarter_sin_sound (x : ℝ) (k : ℤ) (s c : Bounds)
    (hs : s.encloses (Real.sin (x-(k : ℝ)*Real.pi/2)))
    (hc : c.encloses (Real.cos (x-(k : ℝ)*Real.pi/2))) :
    (quarterSin k s c).encloses (Real.sin x) := by
  let r := x-(k : ℝ)*Real.pi/2
  change s.encloses (Real.sin r) at hs
  change c.encloses (Real.cos r) at hc
  have h : Real.sin x = Real.sin (r+(↑(k%4) : ℝ)*Real.pi/2) := by
    conv_lhs => rw [quarter_decomposition x k]
    rw [Real.sin_add_int_mul_two_pi]
  rw [h]
  have hq : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases hq with hq|hq|hq|hq
  · simpa [quarterSin,hq] using hs
  · simpa [quarterSin,hq,Real.sin_add_pi_div_two] using hc
  · simp only [quarterSin,hq,Int.reduceEq,ite_false,ite_true,Int.cast_ofNat]
    rw [show r+2*Real.pi/2 = r+Real.pi by ring,Real.sin_add_pi]
    exact neg_sound _ _ hs
  · simp only [quarterSin,hq,Int.reduceEq,ite_false,Int.cast_ofNat]
    rw [show r+3*Real.pi/2 = (r+Real.pi/2)+Real.pi by ring,Real.sin_add_pi,Real.sin_add_pi_div_two]
    exact neg_sound _ _ hc

theorem quarter_cos_sound (x : ℝ) (k : ℤ) (s c : Bounds)
    (hs : s.encloses (Real.sin (x-(k : ℝ)*Real.pi/2)))
    (hc : c.encloses (Real.cos (x-(k : ℝ)*Real.pi/2))) :
    (quarterCos k s c).encloses (Real.cos x) := by
  let r := x-(k : ℝ)*Real.pi/2
  change s.encloses (Real.sin r) at hs
  change c.encloses (Real.cos r) at hc
  have h : Real.cos x = Real.cos (r+(↑(k%4) : ℝ)*Real.pi/2) := by
    conv_lhs => rw [quarter_decomposition x k]
    rw [Real.cos_add_int_mul_two_pi]
  rw [h]
  have hq : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases hq with hq|hq|hq|hq
  · simpa [quarterCos,hq] using hc
  · simpa [quarterCos,hq,Real.cos_add_pi_div_two] using neg_sound s _ hs
  · simp only [quarterCos,hq,Int.reduceEq,ite_false,ite_true,Int.cast_ofNat]
    rw [show r+2*Real.pi/2 = r+Real.pi by ring,Real.cos_add_pi]
    exact neg_sound _ _ hc
  · simp only [quarterCos,hq,Int.reduceEq,ite_false,Int.cast_ofNat]
    rw [show r+3*Real.pi/2 = (r+Real.pi/2)+Real.pi by ring,Real.cos_add_pi,Real.cos_add_pi_div_two,neg_neg]
    exact hs

/-- The selected index is checked, not assumed accurate. The residual's
    uncertainty is added using the global 1-Lipschitz sin/cos inequalities. -/
def sincosReduced (x : ℚ) (k : ℤ) (p n : ℕ) : Option (Bounds × Bounds) :=
  let r := quarterResidual x k p
  let e := quarterError k p
  if |r| < 1 then
    let s := widen (Bounds.around (sinApprox r n) (oddRadius r n)) e
    let c := widen (Bounds.around (cosApprox r n) (evenRadius r n)) e
    some (quarterSin k s c,quarterCos k s c)
  else none

theorem sincos_reduced_sound (x : ℚ) (k : ℤ) (p n : ℕ) (s c : Bounds)
    (h : sincosReduced x k p n = some (s,c)) :
    s.encloses (Real.sin (x : ℝ)) ∧ c.encloses (Real.cos (x : ℝ)) := by
  unfold sincosReduced at h
  dsimp only at h
  split at h
  next hr =>
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨h1,h2⟩ := h
    subst s
    subst c
    have he := quarter_error x k p
    have hs := (Real.abs_sin_sub_sin_le ((x : ℝ)-(k : ℝ)*Real.pi/2) (quarterResidual x k p : ℝ)).trans he
    have hc := (Real.abs_cos_sub_cos_le ((x : ℝ)-(k : ℝ)*Real.pi/2) (quarterResidual x k p : ℝ)).trans he
    have hsb := widen_sound _ _ _ _ (BinaryRangeReduction.around_sound _ _ _ (sin_error _ n hr)) hs
    have hcb := widen_sound _ _ _ _ (BinaryRangeReduction.around_sound _ _ _ (cos_error _ n hr)) hc
    exact ⟨quarter_sin_sound _ _ _ _ hsb hcb,quarter_cos_sound _ _ _ _ hsb hcb⟩
  next _ => contradiction

def sincosFull (x : ℚ) (p n : ℕ) : Option (Bounds × Bounds) :=
  if 0 < piApprox p then sincosReduced x (quarterIndex x p) p n else none

theorem sincos_full_sound (x : ℚ) (p n : ℕ) (s c : Bounds)
    (h : sincosFull x p n = some (s,c)) :
    s.encloses (Real.sin (x : ℝ)) ∧ c.encloses (Real.cos (x : ℝ)) := by
  unfold sincosFull at h
  split at h
  · exact sincos_reduced_sound _ _ _ _ _ _ h
  · contradiction

def tanFull (x : ℚ) (p n : ℕ) : Option Bounds := do
  let (s,c) ← sincosFull x p n
  quotient s c

theorem tan_full_sound (x : ℚ) (p n : ℕ) (b : Bounds) (h : tanFull x p n = some b) :
    Real.cos (x : ℝ) ≠ 0 ∧ b.encloses (Real.tan (x : ℝ)) := by
  unfold tanFull at h
  cases ht : sincosFull x p n <;> simp [ht] at h
  next pair =>
    obtain ⟨s,c⟩ := pair
    have he := sincos_full_sound _ _ _ _ _ ht
    rw [Real.tan_eq_sin_div_cos]
    exact quotient_sound _ _ _ _ _ he.1 he.2 h

end AxiomADResearch.TrigRangeCertificates
