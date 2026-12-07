import LogPowerMass
import IncompleteGammaShape
import IncompleteBetaShape

namespace AxiomADResearch.ShapeNumericalCertificates
open LogPowerMass ShapeMomentCalculus IncompleteGammaShape IncompleteBetaShape
open IncompleteGammaCertificates IncompleteBetaCertificates WeightedProbabilityIntegrals
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open GammaDerivativeCertificates LogGammaCertificate Real Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 4000000

/-- Integer powers of an enclosed (possibly negative) logarithm. -/
def boundsPow (a : Bounds) : ℕ → Bounds
  | 0 => ⟨1,1⟩
  | n+1 => product (boundsPow a n) a

theorem bounds_pow_sound (a : Bounds) (x : ℝ) (ha : a.encloses x) (n : ℕ) :
    (boundsPow a n).encloses (x^n) := by
  induction n with
  | zero => norm_num [boundsPow,Bounds.encloses]
  | succ n ih => simpa only [boundsPow,pow_succ] using product_sound _ _ _ _ ih ha

def gammaMomentCell (a l r : ℚ) (k order : ℕ) : Option Bounds :=
  if k ≠ 1 ∨ r ≤ 1 ∨ 1 ≤ l then do
    let m ← logMass a l r k order
    let low ← expFull (-r) order
    let high ← expFull (-l) order
    pure (product m ⟨low.lo,high.hi⟩)
  else none

theorem gamma_moment_cell_sound (a l r : ℚ) (k order : ℕ) (v : Bounds)
    (h : gammaMomentCell a l r k order = some v) :
    v.encloses (∫ t in (l:ℝ)..(r:ℝ), momentIntegrand a k (fun t => Real.exp (-t)) t) := by
  unfold gammaMomentCell at h
  split at h
  next hs =>
    cases hm : logMass a l r k order <;> simp [hm] at h
    next m =>
      cases hl : expFull (-r) order <;> simp [hl] at h
      next low =>
        cases hh : expFull (-l) order <;> simp [hh] at h
        next high =>
          subst v
          obtain ⟨ha,hlo,hr,hk,he⟩ := log_mass_sound _ _ _ _ _ _ hm
          have hl' := exp_full_sound _ _ _ hl
          have hh' := exp_full_sound _ _ _ hh
          push_cast at hl' hh'
          have hside : k ≠ 1 ∨ (r:ℝ) ≤ 1 ∨ 1 ≤ (l:ℝ) := by exact_mod_cast hs
          unfold momentIntegrand
          apply signed_weighted_product (fun t => t^((a:ℝ)-1)*Real.log t^k) (fun t => Real.exp (-t))
            _ _ _ _ (by exact_mod_cast hr) (log_weight_integrable _ _ _ k (by exact_mod_cast ha) (by exact_mod_cast hlo) (by exact_mod_cast hr))
            (by fun_prop) (log_weight_sign _ _ _ k (by exact_mod_cast hlo) hk hside) _ he
          intro t ht
          exact ⟨hl'.1.trans (Real.exp_monotone (by linarith [ht.2])), (Real.exp_monotone (by linarith [ht.1])).trans hh'.2⟩
  next _ => contradiction

/-- Split at one to keep the first log-weighted mass of constant sign. -/
def gammaMomentFull (a x : ℚ) (k depth n order : ℕ) : Option Bounds :=
  if 0 < a ∧ 0 ≤ x ∧ k ≤ 2 then do
    let mid := min 1 x
    let left ← splitIntegral (fun l r => gammaMomentCell a l r k order) depth 0 mid
    let right ← splitIntegral (fun l r => gammaMomentCell a l r k order) depth mid x
    let g ← gammaFull a n order
    quotient (add left right) g
  else none

theorem gamma_moment_full_sound (a x : ℚ) (k depth n order : ℕ) (v : Bounds)
    (h : gammaMomentFull a x k depth n order = some v) :
    0 < a ∧ 0 ≤ x ∧ k ≤ 2 ∧ v.encloses (gammaMoment a x k) := by
  unfold gammaMomentFull at h
  split at h
  next hx =>
    let mid : ℚ := min 1 x
    have hl : 0 ≤ mid := le_min (by norm_num) hx.2.1
    have hr : mid ≤ x := min_le_right _ _
    change (do
      let left ← splitIntegral (fun l r => gammaMomentCell a l r k order) depth 0 mid
      let right ← splitIntegral (fun l r => gammaMomentCell a l r k order) depth mid x
      let g ← gammaFull a n order
      quotient (add left right) g) = some v at h
    cases hleft : splitIntegral (fun l r => gammaMomentCell a l r k order) depth 0 mid <;> simp [hleft] at h
    next left =>
      cases hright : splitIntegral (fun l r => gammaMomentCell a l r k order) depth mid x <;> simp [hright] at h
      next right =>
        cases hg : gammaFull a n order <;> simp [hg] at h
        next g =>
          let f := momentIntegrand (a:ℝ) k (fun t => Real.exp (-t))
          have hi (l r : ℚ) (h0 : 0 ≤ l) (hle : l ≤ r) : IntervalIntegrable f volume (l:ℝ) (r:ℝ) := by
            unfold f momentIntegrand
            apply (log_weight_integrable _ _ _ k (by exact_mod_cast hx.1) (by exact_mod_cast h0) (by exact_mod_cast hle)).mul_continuousOn
            fun_prop
          have he := split_integral_sound _ f 0 mid (fun l r v _ _ _ hh => gamma_moment_cell_sound a l r k order v hh)
            (fun l r h0 hle _ => hi l r h0 hle) depth 0 mid left le_rfl hl le_rfl hleft
          have hf := split_integral_sound _ f mid x (fun l r v _ _ _ hh => gamma_moment_cell_sound a l r k order v hh)
            (fun l r h0 hle _ => hi l r (hl.trans h0) hle) depth mid x right le_rfl hr le_rfl hright
          have hs := add_sound left right _ _ he hf
          rw [intervalIntegral.integral_add_adjacent_intervals (hi 0 mid le_rfl hl) (hi mid x hl hr)] at hs
          have hv := (quotient_sound _ _ _ _ _ hs (gamma_full_sound _ _ _ _ hg).2 h).2
          exact ⟨hx.1,hx.2.1,hx.2.2,by simpa only [gammaMoment,moment,Rat.cast_zero,f] using hv⟩
  next _ => contradiction

/-- The non-singular right factor is enclosed by endpoint ranges;
    the logarithm may be negative and is multiplied with signed interval arithmetic. -/
def betaMomentCell (a b l r : ℚ) (i j order : ℕ) : Option Bounds :=
  if r < 1 then do
    let m ← logMass a l r i order
    let u ← powFull (1-l) (b-1) order
    let v ← powFull (1-r) (b-1) order
    let lo ← logAuto (1-r) order
    let hi ← logAuto (1-l) order
    pure (product m (product ⟨min u.lo v.lo,max u.hi v.hi⟩ (boundsPow ⟨lo.lo,hi.hi⟩ j)))
  else none

theorem beta_moment_cell_sound (a b l r : ℚ) (i j order : ℕ) (v : Bounds)
    (h : betaMomentCell a b l r i j order = some v) :
    v.encloses (∫ t in (l:ℝ)..(r:ℝ), momentIntegrand a i (betaWeight b j) t) := by
  unfold betaMomentCell at h
  split at h
  next hu =>
    cases hm : logMass a l r i order <;> simp [hm] at h
    next m =>
      cases hl : powFull (1-l) (b-1) order <;> simp [hl] at h
      next u =>
        cases hr : powFull (1-r) (b-1) order <;> simp [hr] at h
        next w =>
          cases hlo : logAuto (1-r) order <;> simp [hlo] at h
          next lo =>
            cases hhi : logAuto (1-l) order <;> simp [hhi] at h
            next hi =>
              subst v
              obtain ⟨ha,h0,hle,hk,he⟩ := log_mass_sound _ _ _ _ _ _ hm
              have hle' : (l:ℝ) ≤ r := by exact_mod_cast hle
              have hu' : (r:ℝ) < 1 := by exact_mod_cast hu
              have hu0 := (pow_full_sound _ _ _ _ hl).2
              have hw0 := (pow_full_sound _ _ _ _ hr).2
              have hloglo := (log_auto_sound _ _ _ hlo).2
              have hloghi := (log_auto_sound _ _ _ hhi).2
              push_cast at hu0 hw0 hloglo hloghi
              unfold momentIntegrand
              apply signed_weighted_product (fun t => t^((a:ℝ)-1)*Real.log t^i) (betaWeight b j)
                _ _ _ _ hle' (log_weight_integrable _ _ _ i (by exact_mod_cast ha) (by exact_mod_cast h0) hle')
                (by apply continuousOn_of_forall_continuousAt; intro t ht; exact weight_cont_at _ _ _ (ht.2.trans_lt hu'))
                (log_weight_sign _ _ _ i (by exact_mod_cast h0) hk (Or.inr (Or.inl hu'.le))) _ he
              intro t ht
              have hpow : (⟨min u.lo w.lo,max u.hi w.hi⟩ : Bounds).encloses ((1-t)^((b:ℝ)-1)) := by
                have hh := beta_multiplier_range (b:ℝ) l r t ht hu'
                unfold Bounds.encloses; push_cast
                exact ⟨(min_le_min hu0.1 hw0.1).trans hh.1, hh.2.trans (max_le_max hu0.2 hw0.2)⟩
              have hlog : (⟨lo.lo,hi.hi⟩ : Bounds).encloses (Real.log (1-t)) := by
                exact ⟨hloglo.1.trans (Real.log_le_log (by linarith) (by linarith [ht.2])),
                  (Real.log_le_log (by linarith [ht.2]) (by linarith [ht.1])).trans hloghi.2⟩
              exact product_sound _ _ _ _ hpow (bounds_pow_sound _ _ hlog j)
  next _ => contradiction

def betaMomentFull (a b x : ℚ) (i j depth n order : ℕ) : Option Bounds :=
  if 0 < a ∧ 0 < b ∧ 0 ≤ x ∧ x < 1 ∧ i+j ≤ 2 then do
    let m ← splitIntegral (fun l r => betaMomentCell a b l r i j order) depth 0 x
    let z ← betaNormFull a b n order
    quotient m z
  else none

theorem beta_moment_full_sound (a b x : ℚ) (i j depth n order : ℕ) (v : Bounds)
    (h : betaMomentFull a b x i j depth n order = some v) :
    0 < a ∧ 0 < b ∧ 0 ≤ x ∧ x < 1 ∧ i+j ≤ 2 ∧ v.encloses (betaMoment a b x i j) := by
  unfold betaMomentFull at h
  split at h
  next hx =>
    cases hm : splitIntegral (fun l r => betaMomentCell a b l r i j order) depth 0 x <;> simp [hm] at h
    next m =>
      cases hz : betaNormFull a b n order <;> simp [hz] at h
      next z =>
        let f := momentIntegrand (a:ℝ) i (betaWeight b j)
        have hi (l r : ℚ) (h0 : 0 ≤ l) (hle : l ≤ r) (hr : r ≤ x) : IntervalIntegrable f volume (l:ℝ) (r:ℝ) := by
          unfold f momentIntegrand
          apply (log_weight_integrable _ _ _ i (by exact_mod_cast hx.1) (by exact_mod_cast h0) (by exact_mod_cast hle)).mul_continuousOn
          apply continuousOn_of_forall_continuousAt
          intro t ht
          rw [uIcc_of_le (by exact_mod_cast hle)] at ht
          exact weight_cont_at _ _ _ (ht.2.trans_lt (by exact_mod_cast hr.trans_lt hx.2.2.2.1))
        have he := split_integral_sound _ f 0 x (fun l r v _ _ _ hh => beta_moment_cell_sound a b l r i j order v hh)
          hi depth 0 x m le_rfl hx.2.2.1 le_rfl hm
        have hv := (quotient_sound _ _ _ _ _ he (beta_norm_full_sound _ _ _ _ _ hz).2.2 h).2
        exact ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2,by simpa only [betaMoment,betaRawMoment,moment,Rat.cast_zero,f] using hv⟩
  next _ => contradiction

end AxiomADResearch.ShapeNumericalCertificates
