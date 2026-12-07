module
public import BesselArgumentJets
public import HypergeometricArgumentJets

@[expose] public section

namespace AxiomADResearch.BesselNumericalJets
open BesselArgumentJets SeriesTailCertificates HypergeometricArgumentJets
open scoped BigOperators

def rationalTerm (n k : ℕ) (z : ℚ) : ℚ := z^k/((k.factorial:ℚ)*((n+k).factorial:ℚ))

theorem cast_rational_term (n k : ℕ) (z : ℚ) : ((rationalTerm n k z:ℚ):ℝ) = baseTerm n k z := by
  simp [rationalTerm,baseTerm]

def baseRatio {K : Type*} [Field K] [LinearOrder K] (n N : ℕ) (z : K) : K :=
  |z| / (((N:K)+1)*((n:K)+N+1))

theorem base_term_rec (n k : ℕ) (z : ℝ) :
    baseTerm n (k+1) z = baseTerm n k z * (z/(((k:ℝ)+1)*((n:ℝ)+k+1))) := by
  unfold baseTerm
  rw [pow_succ,Nat.factorial_succ,show n+(k+1) = (n+k)+1 by omega,Nat.factorial_succ]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem base_ratio_bound (n N : ℕ) (z : ℝ) : TailRatio (fun k => baseTerm n k z) N (baseRatio n N z) := by
  intro k hk
  change ‖baseTerm n (k+1) z‖ ≤ baseRatio n N z * ‖baseTerm n k z‖
  rw [base_term_rec,norm_mul]
  simp only [Real.norm_eq_abs]
  rw [abs_div,abs_of_pos (show (0:ℝ) < ((k:ℝ)+1)*((n:ℝ)+k+1) by positivity)]
  have hNk : (N:ℝ) ≤ k := by exact_mod_cast hk
  have hd : (0:ℝ) < ((N:ℝ)+1)*((n:ℝ)+N+1) := by positivity
  have hle : ((N:ℝ)+1)*((n:ℝ)+N+1) ≤ ((k:ℝ)+1)*((n:ℝ)+k+1) := by gcongr
  have he := div_le_div_of_nonneg_left (abs_nonneg z) hd hle
  unfold baseRatio
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (mul_comm _ _)

def certifyBase (n N : ℕ) (z : ℚ) : Option (ℚ × ℚ) :=
  let r := baseRatio n N z
  if r < 1 then some (∑ k ∈ Finset.range N, rationalTerm n k z, |rationalTerm n N z|/(1-r)) else none

theorem certify_base_sound (n N : ℕ) (z : ℚ) (b : ℚ × ℚ) (h : certifyBase n N z = some b) : Encloses b (base n z) := by
  unfold certifyBase at h
  dsimp only at h
  split at h
  next hr =>
    cases h
    have hr' : baseRatio n N (z:ℝ) < 1 := by
      have he : ((baseRatio n N z:ℚ):ℝ) < 1 := by exact_mod_cast hr
      simpa [baseRatio] using he
    unfold Encloses base
    push_cast
    simp_rw [cast_rational_term]
    have he : ((baseRatio n N z:ℚ):ℝ) = baseRatio n N (z:ℝ) := by simp [baseRatio]
    rw [he]
    exact ratio_tail_error _ _ _ (by unfold baseRatio; positivity) hr' (base_ratio_bound _ _ _)
  next _ => contradiction

def addBall (a b : ℚ × ℚ) : ℚ × ℚ := (a.1+b.1,a.2+b.2)

theorem add_ball_sound (a b : ℚ × ℚ) (x y : ℝ) (hx : Encloses a x) (hy : Encloses b y) :
    Encloses (addBall a b) (x+y) := by
  unfold Encloses addBall at *
  push_cast
  rw [show x+y-((a.1:ℝ)+(b.1:ℝ)) = (x-a.1)+(y-b.1) by ring]
  exact (abs_add_le _ _).trans (add_le_add hx hy)

def certifyJet (s : ℚ) (n N : ℕ) (x : ℚ) : Option ((ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) := do
  let z := s*(x/2)^2
  let b0 ← certifyBase n N z
  let b1 ← certifyBase (n+1) N z
  let b2 ← certifyBase (n+2) N z
  let p0 := (x/2)^n
  let p1 := (n:ℚ)*(x/2)^(n-1)/2
  let p2 := (n:ℚ)*((n-1:ℕ):ℚ)*(x/2)^(n-2)/4
  let t := s*x/2
  pure (scaleBall p0 b0, addBall (scaleBall p1 b0) (scaleBall (p0*t) b1),
    addBall (addBall (scaleBall p2 b0) (scaleBall (2*p1*t+p0*s/2) b1)) (scaleBall (p0*t^2) b2))

theorem certify_jet_sound (s : ℚ) (n N : ℕ) (x : ℚ) (v d h : ℚ × ℚ)
    (hh : certifyJet s n N x = some (v,d,h)) :
    Encloses v (BesselSeriesCertificates.value s n x) ∧
    Encloses d (deriv (BesselSeriesCertificates.value s n) x) ∧
    Encloses h (deriv (deriv (BesselSeriesCertificates.value s n)) x) := by
  unfold certifyJet at hh
  dsimp only at hh
  obtain ⟨b0,h0,hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨b1,h1,hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨b2,h2,hh⟩ := Option.bind_eq_some_iff.mp hh
  simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hh
  obtain ⟨rfl,rfl,rfl⟩ := hh
  have e0 := certify_base_sound _ _ _ _ h0
  have e1 := certify_base_sound _ _ _ _ h1
  have e2 := certify_base_sound _ _ _ _ h2
  rw [value_eq_base,(value_derivative _ _ _).deriv,(value_second_derivative _ _ _).deriv]
  refine ⟨?_,?_,?_⟩
  · have he := scale_ball_sound ((x/2)^n) _ _ e0
    push_cast at he
    exact he
  · have he := add_ball_sound _ _ _ _ (scale_ball_sound ((n:ℚ)*(x/2)^(n-1)/2) _ _ e0)
        (scale_ball_sound ((x/2)^n*(s*x/2)) _ _ e1)
    push_cast at he
    unfold score p p1 u
    convert he using 1
    ring
  · have he := add_ball_sound _ _ _ _
        (add_ball_sound _ _ _ _ (scale_ball_sound ((n:ℚ)*((n-1:ℕ):ℚ)*(x/2)^(n-2)/4) _ _ e0)
          (scale_ball_sound (2*((n:ℚ)*(x/2)^(n-1)/2)*(s*x/2)+(x/2)^n*s/2) _ _ e1))
        (scale_ball_sound ((x/2)^n*(s*x/2)^2) _ _ e2)
    push_cast at he
    unfold curvature p p1 p2 u
    convert he using 1
    ring

end AxiomADResearch.BesselNumericalJets
