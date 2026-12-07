import ScalarJetPrimitives

namespace AxiomADResearch.FixedIntegerPowerJets
open BinaryRangeReduction StableRangeCertificates SignedIntervalCertificates ElementaryRangeCertificates
open ScalarJetAlgebra ScalarJetPrimitives
open Filter Set
open scoped Topology
set_option maxHeartbeats 1000000

/-- The exponent is discrete fixed data, never an active real argument.
    A nonnegative integer power is a polynomial even across zero. -/
noncomputable def intExact (m : ℤ) (x : ℝ) : ScalarJet ℝ :=
  ⟨x^m,(m:ℝ)*x^(m-1),(m:ℝ)*((m:ℝ)-1)*x^(m-2)⟩

theorem int_exact_jet (m : ℤ) (x : ℝ) (hx : x ≠ 0 ∨ 0 ≤ m) :
    IsJet (fun t : ℝ => t^m) x (intExact m x) := by
  have hnear : ∀ᶠ y in 𝓝 x, y ≠ 0 ∨ 0 ≤ m := by
    rcases hx with h | h
    · exact (show ∀ᶠ y in 𝓝 x, y ≠ 0 from isOpen_ne.mem_nhds h).mono fun _ hy => Or.inl hy
    · exact Eventually.of_forall fun _ => Or.inr h
  have hj : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t : ℝ => t^m) ((m:ℝ)*y^(m-1)) y :=
    hnear.mono fun y hy => hasDerivAt_zpow m y hy
  have hsecond : HasDerivAt (fun t : ℝ => (m:ℝ)*t^(m-1))
      ((m:ℝ)*((m:ℝ)-1)*x^(m-2)) x := by
    by_cases hz : m = 0
    · subst m
      simpa using (hasDerivAt_const x (0:ℝ))
    have hguard : x ≠ 0 ∨ 0 ≤ m-1 := by
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hd := (hasDerivAt_zpow (m-1) x hguard).const_mul (m:ℝ)
    convert hd using 1
    rw [show m-1-1 = m-2 by omega,Int.cast_sub,Int.cast_one]
    ring
  exact jet_of_field _ _ _ _ hj hsecond

theorem int_zero_exponent (x : ℝ) : intExact 0 x = constantExact 1 := by
  simp [intExact,constantExact]

theorem int_one_exponent (x : ℝ) : intExact 1 x = inputExact x := by
  simp [intExact,inputExact]

theorem int_zero_base_constant : intExact 0 0 = ⟨1,0,0⟩ := by
  rw [int_zero_exponent]; rfl

theorem int_zero_base_linear : intExact 1 0 = ⟨0,1,0⟩ := by
  rw [int_one_exponent]; rfl

theorem int_zero_base_square : intExact 2 0 = ⟨0,0,2⟩ := by
  norm_num [intExact]

theorem int_zero_base_high (m : ℤ) (hm : 3 ≤ m) : intExact m 0 = ⟨0,0,0⟩ := by
  have h1 : m ≠ 0 := by omega
  have h2 : m-1 ≠ 0 := by omega
  have h3 : m-2 ≠ 0 := by omega
  simp [intExact,zero_zpow _ h1,zero_zpow _ h2,zero_zpow _ h3]

/-- Tight enough for a reference; repeated signed interval products work
    even when the interval straddles zero. -/
def natPowBounds (a : Bounds) : ℕ → Bounds
  | 0 => point 1
  | n+1 => product (natPowBounds a n) a

theorem nat_pow_bounds_sound (a : Bounds) (x : ℝ) (h : a.encloses x) (n : ℕ) :
    (natPowBounds a n).encloses (x^n) := by
  induction n with
  | zero => simpa [natPowBounds] using point_sound 1
  | succ n ih => simpa only [natPowBounds,pow_succ] using product_sound _ _ _ _ ih h

/-- Take the reciprocal of the input, rather than a potentially widened
    polynomial enclosure. This makes every sign-definite interval eligible. -/
def intPowBounds (a : Bounds) : ℤ → Option Bounds
  | .ofNat n => some (natPowBounds a n)
  | .negSucc n => (reciprocal a).map fun b => natPowBounds b (n+1)

theorem int_pow_bounds_sound (a : Bounds) (x : ℝ) (ha : a.encloses x) (m : ℤ) (b : Bounds)
    (h : intPowBounds a m = some b) : (x ≠ 0 ∨ 0 ≤ m) ∧ b.encloses (x^m) := by
  cases m with
  | ofNat n =>
    simp [intPowBounds] at h
    subst b
    exact ⟨Or.inr (Int.natCast_nonneg n),by simpa using nat_pow_bounds_sound a x ha n⟩
  | negSucc n =>
    unfold intPowBounds at h
    cases hr : reciprocal a with
    | none => simp [hr] at h
    | some c =>
      simp [hr] at h
      subst b
      obtain ⟨hx,hc⟩ := reciprocal_sound _ _ _ ha hr
      refine ⟨Or.inl hx,?_⟩
      rw [zpow_negSucc,← inv_pow]
      simpa only [one_div] using nat_pow_bounds_sound c (1/x) hc (n+1)

theorem int_pow_bounds_total (a : Bounds) (m : ℤ)
    (h : 0 ≤ m ∨ 0 < a.lo ∨ a.hi < 0) : ∃ b, intPowBounds a m = some b := by
  cases m with
  | ofNat n => exact ⟨_,rfl⟩
  | negSucc n =>
    have hs : 0 < a.lo ∨ a.hi < 0 := h.resolve_left (by omega)
    exact ⟨natPowBounds ⟨1/a.hi,1/a.lo⟩ (n+1),by simp [intPowBounds,reciprocal,hs]⟩

/-- Special cases 0 and 1 are exact, so evaluating an irrelevant negative
    power is never required at zero. -/
def intJet (a : Bounds) (m : ℤ) : Option (ScalarJet Bounds) :=
  if m = 0 then some (constantBounds (point 1))
  else if m = 1 then some (inputBounds a)
  else do
    let v ← intPowBounds a m
    let d ← intPowBounds a (m-1)
    let h ← intPowBounds a (m-2)
    pure ⟨v,scale d (m:ℚ),scale h ((m:ℚ)*((m:ℚ)-1))⟩

theorem int_jet_sound (a : Bounds) (x : ℝ) (ha : a.encloses x) (m : ℤ) (b : ScalarJet Bounds)
    (h : intJet a m = some b) : (x ≠ 0 ∨ 0 ≤ m) ∧ b.encloses (intExact m x) := by
  unfold intJet at h
  split at h
  next hm =>
    subst m
    cases h
    rw [int_zero_exponent]
    exact ⟨Or.inr le_rfl,by simpa using constant_bounds_sound (point 1) (1:ℝ) (point_sound 1)⟩
  next _ =>
    split at h
    next hm =>
      subst m
      cases h
      rw [int_one_exponent]
      exact ⟨Or.inr (by norm_num),input_bounds_sound a x ha⟩
    next _ =>
      obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
      simp only [Option.pure_def,Option.some.injEq] at h
      subst b
      obtain ⟨hg,hev⟩ := int_pow_bounds_sound a x ha m v hv
      have hed := (int_pow_bounds_sound a x ha (m-1) d hd).2
      have heq := (int_pow_bounds_sound a x ha (m-2) q hq).2
      refine ⟨hg,hev,?_,?_⟩
      · simpa [intExact] using scale_sound d (m:ℚ) _ hed
      · simpa [intExact,mul_assoc] using scale_sound q ((m:ℚ)*((m:ℚ)-1)) _ heq

theorem int_jet_total (a : Bounds) (m : ℤ)
    (h : 0 ≤ m ∨ 0 < a.lo ∨ a.hi < 0) : ∃ b, intJet a m = some b := by
  unfold intJet
  split
  · exact ⟨_,rfl⟩
  · rename_i h0
    split
    · exact ⟨_,rfl⟩
    · rename_i h1
      obtain ⟨v,hv⟩ := int_pow_bounds_total a m h
      have hm1 : 0 ≤ m-1 ∨ 0 < a.lo ∨ a.hi < 0 := h.imp (by omega) id
      have hm2 : 0 ≤ m-2 ∨ 0 < a.lo ∨ a.hi < 0 := h.imp (by omega) id
      obtain ⟨d,hd⟩ := int_pow_bounds_total a (m-1) hm1
      obtain ⟨q,hq⟩ := int_pow_bounds_total a (m-2) hm2
      exact ⟨⟨v,scale d (m:ℚ),scale q ((m:ℚ)*((m:ℚ)-1))⟩,by simp [hv,hd,hq]⟩

theorem int_jet_rejects_negative_at_zero (a : Bounds) (ha : a.encloses 0) (m : ℤ) (hm : m < 0) :
    intJet a m = none := by
  cases h : intJet a m with
  | none => rfl
  | some b =>
    have hh := (int_jet_sound a 0 ha m b h).1
    exact False.elim (hh.elim (fun h => h rfl) (fun h => (not_le_of_gt hm) h))

theorem int_curve_certificate {f : ℝ → ℝ} {x : ℝ} {j : ScalarJet ℝ}
    (hj : IsJet f x j) (a : ScalarJet Bounds) (ha : a.encloses j) (m : ℤ) (b : ScalarJet Bounds)
    (h : intJet a.value m = some b) :
    ∃ r, IsJet (fun t => f t^m) x r ∧ (compBounds b a).encloses r := by
  have hfx : a.value.encloses (f x) := hj.value_eq ▸ ha.1
  obtain ⟨hg,he⟩ := int_jet_sound _ _ hfx m b h
  exact ⟨_,comp_jet (int_exact_jet m (f x) hg) hj,comp_bounds_sound he ha⟩

end AxiomADResearch.FixedIntegerPowerJets
