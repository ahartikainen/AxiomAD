module
public import RationalQuadrature
public import OwenTReference

@[expose] public section

namespace AxiomADResearch.OwenTNumericalJets
open RationalQuadrature OwenTReference MeasureTheory
set_option maxHeartbeats 600000

def den (t : Interval) : Interval := plus (point 1) (square t)

theorem den_positive (t : Interval) : 0 < (den t).lo := by
  unfold den plus point square
  dsimp only
  linarith [le_max_left (0:ℚ) (product t t).lo]

theorem den_sound (t : Interval) (x : ℝ) (ht : Encloses t x) : Encloses (den t) (1+x^2) := by
  simpa only [den,Rat.cast_one] using plus_sound _ _ _ _ (point_sound 1) (square_sound t x ht)

def exponential (n : ℕ) (h t : Interval) : Interval :=
  expInterval (scale (-1/2) (product (square h) (den t))) n

theorem exponential_sound (n : ℕ) (h t : Interval) (x y : ℝ)
    (hx : Encloses h x) (hy : Encloses t y) :
    Encloses (exponential n h t) (Real.exp (-x^2*(1+y^2)/2)) := by
  have he := exp_interval_sound _ n _ (scale_sound (-1/2) _ _ (product_sound _ _ _ _
    (square_sound h x hx) (den_sound t y hy)))
  unfold exponential
  convert he using 2
  push_cast
  ring

def valueKernel (n : ℕ) (h t : Interval) : Interval :=
  product (exponential n h t) (positiveInv (den t))

theorem value_kernel_sound (n : ℕ) (h t : Interval) (x y : ℝ)
    (hx : Encloses h x) (hy : Encloses t y) : Encloses (valueKernel n h t) (kernel x y) := by
  have he := product_sound _ _ _ _ (exponential_sound n h t x y hx hy)
    (positive_inv_sound _ _ (den_sound t y hy) (den_positive t))
  simpa [valueKernel,kernel,div_eq_mul_inv] using he

def hKernel (n : ℕ) (h t : Interval) : Interval := product (neg h) (exponential n h t)

theorem h_kernel_sound (n : ℕ) (h t : Interval) (x y : ℝ)
    (hx : Encloses h x) (hy : Encloses t y) : Encloses (hKernel n h t) (dhKernel x y) := by
  exact product_sound _ _ _ _ (neg_sound h x hx) (exponential_sound n h t x y hx hy)

def hhKernel (n : ℕ) (h t : Interval) : Interval :=
  product (plus (product (square h) (den t)) (point (-1))) (exponential n h t)

theorem hh_kernel_sound (n : ℕ) (h t : Interval) (x y : ℝ)
    (hx : Encloses h x) (hy : Encloses t y) : Encloses (hhKernel n h t) (dhhKernel x y) := by
  have he := product_sound _ _ _ _ (plus_sound _ _ _ _ (product_sound _ _ _ _
    (square_sound h x hx) (den_sound t y hy)) (point_sound (-1))) (exponential_sound n h t x y hx hy)
  simpa [hhKernel,dhhKernel,sub_eq_add_neg] using he

def aKernel (n : ℕ) (h t : Interval) : Interval :=
  product (product (neg t) (plus (square h) (scale 2 (positiveInv (den t))))) (valueKernel n h t)

theorem a_kernel_sound (n : ℕ) (h t : Interval) (x y : ℝ)
    (hx : Encloses h x) (hy : Encloses t y) : Encloses (aKernel n h t) (daKernel x y) := by
  have he := product_sound _ _ _ _ (product_sound _ _ _ _ (neg_sound t y hy)
    (plus_sound _ _ _ _ (square_sound h x hx) (scale_sound 2 _ _
      (positive_inv_sound _ _ (den_sound t y hy) (den_positive t))))) (value_kernel_sound n h t x y hx hy)
  simpa [aKernel,daKernel,div_eq_mul_inv] using he

/-- Use a fixed integration interval, including negative and zero upper limits. -/
def integrate (n : ℕ) (a : Interval) (f : Interval → Interval) : Interval :=
  product a (grid n (fun b => f (product a b)))

theorem integrate_sound (n : ℕ) (a : Interval) (x : ℝ) (ha : Encloses a x)
    (f : Interval → Interval) (g : ℝ → ℝ) (hg : Continuous g)
    (hf : ∀ b t, Encloses b t → Encloses (f b) (g t)) :
    Encloses (integrate n a f) (∫ t in 0..x, g t) := by
  have he := grid_sound n (fun b => f (product a b)) (fun t => g (x*t))
    (hg.comp (continuous_const.mul continuous_id))
    (fun b t ht => hf _ _ (product_sound a b x t ha ht))
  have he' := product_sound _ _ _ _ ha he
  have eq : (∫ t in 0..x, g t) = x*(∫ t in (0:ℝ)..1, g (x*t)) := by
    by_cases hx : x = 0
    · simp [hx]
    have heq := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) g hx
    simp only [mul_zero,mul_one,smul_eq_mul] at heq
    rw [heq,← mul_assoc,mul_inv_cancel₀ hx,one_mul]
  rw [eq]
  exact he'

def normalization : Interval := positiveInv (scale 2 piInterval)

theorem normalization_sound : Encloses normalization (1/(2*Real.pi)) := by
  have hp : 0 < (scale 2 piInterval).lo := by norm_num [scale,product,point,piInterval]
  simpa [normalization] using positive_inv_sound _ _ (scale_sound 2 piInterval _ pi_sound) hp

def normalize (b : Interval) : Interval := product b normalization

theorem normalize_sound (b : Interval) (x : ℝ) (hb : Encloses b x) : Encloses (normalize b) (x/(2*Real.pi)) := by
  simpa [normalize,div_eq_mul_inv] using product_sound _ _ _ _ hb normalization_sound

structure Jet where
  value : Interval
  h : Interval
  a : Interval
  hh : Interval
  ha : Interval
  aa : Interval
  deriving Repr

def certify (cells precision : ℕ) (h a : Interval) : Jet :=
  ⟨normalize (integrate cells a (valueKernel precision h)),
   normalize (integrate cells a (hKernel precision h)),
   normalize (valueKernel precision h a),
   normalize (integrate cells a (hhKernel precision h)),
   normalize (hKernel precision h a),
   normalize (aKernel precision h a)⟩

/-- An accepted enclosure refers to the actual integral and every scalar
    first/second partial; the arguments themselves may be interval-valued. -/
theorem certify_sound (cells precision : ℕ) (h a : Interval) (x y : ℝ)
    (hx : Encloses h x) (hy : Encloses a y) :
    let j := certify cells precision h a
    Encloses j.value (value x y) ∧
    Encloses j.h (deriv (fun t => value t y) x) ∧
    Encloses j.a (deriv (value x) y) ∧
    Encloses j.hh (deriv (deriv (fun t => value t y)) x) ∧
    Encloses j.ha (deriv (fun t => deriv (fun s => value s t) x) y) ∧
    Encloses j.ha (deriv (fun t => deriv (value t) y) x) ∧
    Encloses j.aa (deriv (deriv (value x)) y) := by
  dsimp only [certify]
  rw [(value_h_deriv x y).deriv,(value_a_deriv x y).deriv,(value_hh_deriv x y).deriv,
    (value_ha_deriv x y).deriv,(value_ah_deriv x y).deriv,(value_aa_deriv x y).deriv]
  have hd : Continuous (dhKernel x) := by unfold dhKernel; fun_prop
  have hdd : Continuous (dhhKernel x) := by unfold dhhKernel; fun_prop
  exact ⟨normalize_sound _ _ (integrate_sound cells a y hy _ _ (kernel_continuous x)
        (fun b t ht => value_kernel_sound precision h b x t hx ht)),
    normalize_sound _ _ (integrate_sound cells a y hy _ _ hd
        (fun b t ht => h_kernel_sound precision h b x t hx ht)),
    normalize_sound _ _ (value_kernel_sound precision h a x y hx hy),
    normalize_sound _ _ (integrate_sound cells a y hy _ _ hdd
        (fun b t ht => hh_kernel_sound precision h b x t hx ht)),
    normalize_sound _ _ (h_kernel_sound precision h a x y hx hy),
    normalize_sound _ _ (h_kernel_sound precision h a x y hx hy),
    normalize_sound _ _ (a_kernel_sound precision h a x y hx hy)⟩

def narrow (tol : ℚ) (b : Interval) : Bool := decide (0 ≤ b.hi-b.lo ∧ b.hi-b.lo ≤ tol)

def admit (cells precision : ℕ) (h a : Interval) (tol : ℚ) : Option Jet :=
  let j := certify cells precision h a
  if narrow tol j.value && narrow tol j.h && narrow tol j.a && narrow tol j.hh && narrow tol j.ha && narrow tol j.aa then some j else none

theorem narrow_sound (tol : ℚ) (b : Interval) (x : ℝ) (hx : Encloses b x) (hn : narrow tol b = true) :
    |((b.lo+b.hi)/2:ℚ)-(x:ℝ)| ≤ (tol:ℝ)/2 := by
  have h := (of_decide_eq_true hn : 0 ≤ b.hi-b.lo ∧ b.hi-b.lo ≤ tol).2
  have ht : (b.hi:ℝ)-(b.lo:ℝ) ≤ tol := by exact_mod_cast h
  unfold Encloses at hx
  push_cast
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2]

theorem admit_widths (cells precision : ℕ) (h a : Interval) (tol : ℚ) (j : Jet)
    (he : admit cells precision h a tol = some j) :
    j = certify cells precision h a ∧ narrow tol j.value = true ∧ narrow tol j.h = true ∧
    narrow tol j.a = true ∧ narrow tol j.hh = true ∧ narrow tol j.ha = true ∧ narrow tol j.aa = true := by
  unfold admit at he
  dsimp only at he
  generalize heq : certify cells precision h a = j0 at he ⊢
  split at he
  next hh =>
    cases he
    simp only [Bool.and_eq_true] at hh
    exact ⟨rfl,hh.1.1.1.1.1,hh.1.1.1.1.2,hh.1.1.1.2,hh.1.1.2,hh.1.2,hh.2⟩
  next _ => contradiction

end AxiomADResearch.OwenTNumericalJets
