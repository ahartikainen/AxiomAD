module
public import BesselKReference

@[expose] public section

namespace AxiomADResearch.BesselKNumericalJets
open RationalQuadrature BesselKReference
set_option maxHeartbeats 600000

def power (a : Interval) : ℕ → Interval
  | 0 => point 1
  | n+1 => product (power a n) a

theorem power_sound (a : Interval) (x : ℝ) (hx : Encloses a x) (m : ℕ) : Encloses (power a m) (x^m) := by
  induction m with
  | zero => simpa only [power,pow_zero,Rat.cast_one] using point_sound 1
  | succ k ih =>
    rw [power,pow_succ]
    exact product_sound _ _ _ _ ih hx

def coshInterval (a : Interval) (n : ℕ) : Interval :=
  scale (1/2) (plus (expInterval a n) (expInterval (neg a) n))

theorem cosh_interval_sound (a : Interval) (n : ℕ) (x : ℝ) (hx : Encloses a x) :
    Encloses (coshInterval a n) (Real.cosh x) := by
  have he := scale_sound (1/2) _ _ (plus_sound _ _ _ _ (exp_interval_sound a n x hx)
    (exp_interval_sound (neg a) n (-x) (neg_sound a x hx)))
  rw [Real.cosh_eq]
  unfold coshInterval
  convert he using 2
  push_cast
  ring

/-- For very negative inputs, allow a conservative zero lower endpoint and
    bound the upper endpoint using the larger of the input and the cap.
    This avoids excessively large rational powers in the deep integral tail. -/
def expClipped (a : Interval) (n cap : ℕ) : Interval :=
  if a.lo < -(cap:ℚ) then ⟨0,(expPoint (max a.hi (-(cap:ℚ))) n).hi⟩ else expInterval a n

theorem exp_clipped_sound (a : Interval) (n cap : ℕ) (x : ℝ) (hx : Encloses a x) :
    Encloses (expClipped a n cap) (Real.exp x) := by
  unfold expClipped
  split
  next _ =>
    have he := exp_point_sound (max a.hi (-(cap:ℚ))) n
    have hl : (a.hi:ℝ) ≤ ((max a.hi (-(cap:ℚ)):ℚ):ℝ) := by exact_mod_cast le_max_left a.hi (-(cap:ℚ))
    exact ⟨by simpa only [Rat.cast_zero] using (Real.exp_pos x).le,(Real.exp_le_exp.mpr (hx.2.trans hl)).trans he.2⟩
  next _ => exact exp_interval_sound a n x hx

def kernelInterval (nu x t : Interval) (m n cap : ℕ) : Interval :=
  let c := coshInterval t n
  product (product (expClipped (neg (product x c)) n cap) (coshInterval (product nu t) n)) (power c m)

theorem kernel_interval_sound (nu x t : Interval) (v y z : ℝ) (hv : Encloses nu v)
    (hy : Encloses x y) (hz : Encloses t z) (m n cap : ℕ) :
    Encloses (kernelInterval nu x t m n cap) (kernel v y m z) := by
  have hc := cosh_interval_sound t n z hz
  have he := exp_clipped_sound _ n cap _ (neg_sound _ _ (product_sound _ _ _ _ hy hc))
  have hn := cosh_interval_sound _ n _ (product_sound nu t v z hv hz)
  have hp := power_sound _ _ hc m
  have h := product_sound _ _ _ _ (product_sound _ _ _ _ he hn) hp
  unfold kernelInterval kernel
  convert h using 2
  ring

/-- Guarded certificate for the improper integral. The tail bound is added
    only to the upper endpoint, because the moment integrand is nonnegative. -/
def certifyMoment (nu x T L : ℚ) (m cells n cap : ℕ) : Option Interval :=
  if 0 < x ∧ 0 ≤ T ∧ 0 < L ∧ |nu|+m+L ≤ x*T/4 then
    let b := OwenTNumericalJets.integrate cells (point T) (fun t => kernelInterval (point nu) (point x) t m n cap)
    some ⟨b.lo,b.hi+(expPoint (-L*T) n).hi/L⟩
  else none

theorem certify_moment_sound (nu x T L : ℚ) (m cells n cap : ℕ) (b : Interval)
    (h : certifyMoment nu x T L m cells n cap = some b) : 0 < (x:ℝ) ∧ Encloses b (moment nu x m) := by
  unfold certifyMoment at h
  split at h
  next hg =>
    obtain ⟨hx,hT,hL,hcut⟩ := hg
    cases h
    have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
    have hT' : 0 ≤ (T:ℝ) := by exact_mod_cast hT
    have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
    have hcut' : |(nu:ℝ)|+m+L ≤ (x:ℝ)*T/4 := by exact_mod_cast hcut
    have hi := OwenTNumericalJets.integrate_sound cells (point T) (T:ℝ) (point_sound T) _ _
      (kernel_continuous (nu:ℝ) (x:ℝ) m) (fun t z hz => kernel_interval_sound _ _ _ _ _ _
        (point_sound nu) (point_sound x) hz m n cap)
    have ht := moment_truncation (nu:ℝ) (x:ℝ) (T:ℝ) (L:ℝ) m hx' hT' hL' hcut'
    have he := exp_point_sound (-L*T) n
    have hr : Real.exp (-(L:ℝ)*(T:ℝ))/(L:ℝ) ≤ ((expPoint (-L*T) n).hi:ℝ)/(L:ℝ) := by
      apply div_le_div_of_nonneg_right _ hL'.le
      simpa only [Rat.cast_mul,Rat.cast_neg] using he.2
    refine ⟨hx',hi.1.trans ht.1,?_⟩
    push_cast
    exact ht.2.trans (add_le_add hi.2 hr)
  next _ => contradiction

def certifyJet (nu x T L : ℚ) (cells n cap : ℕ) : Option (Interval × Interval × Interval) := do
  let v ← certifyMoment nu x T L 0 cells n cap
  let d ← certifyMoment nu x T L 1 cells n cap
  let h ← certifyMoment nu x T L 2 cells n cap
  pure (v,neg d,h)

theorem certify_jet_sound (nu x T L : ℚ) (cells n cap : ℕ) (v d h : Interval)
    (he : certifyJet nu x T L cells n cap = some (v,d,h)) :
    0 < (x:ℝ) ∧ Encloses v (value nu x) ∧ Encloses d (deriv (value nu) x) ∧
      Encloses h (deriv (deriv (value nu)) x) := by
  obtain ⟨v0,hv,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨d0,hd,he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨h0,hh,he⟩ := Option.bind_eq_some_iff.mp he
  simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  obtain ⟨hx,hv⟩ := certify_moment_sound _ _ _ _ _ _ _ _ _ hv
  obtain ⟨_,hd⟩ := certify_moment_sound _ _ _ _ _ _ _ _ _ hd
  obtain ⟨_,hh⟩ := certify_moment_sound _ _ _ _ _ _ _ _ _ hh
  rw [(value_derivative _ _ hx).deriv,(value_second_derivative _ _ hx).deriv]
  exact ⟨hx,hv,neg_sound _ _ hd,hh⟩

end AxiomADResearch.BesselKNumericalJets
