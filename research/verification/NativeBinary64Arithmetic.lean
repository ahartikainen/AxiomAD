import NativeBinary64Cells

open Aeneas Aeneas.Std Result

namespace AxiomADResearch.NativeBinary64Arithmetic
open native_guards NativeBinary64Scale NativeBinary64Cells

def signedCoeff (negative : Bool) (n : Nat) : Int := if negative then -(n : Int) else n

theorem signedCoeff_zero (s : Bool) : signedCoeff s 0 = 0 := by cases s <;> simp [signedCoeff]

theorem signedCoeff_mul (s : Bool) (n k : Nat) :
    signedCoeff s (n*k) = signedCoeff s n * (k : Int) := by cases s <;> simp [signedCoeff]

def coefficientPost (a b : Nat) (an bn : Bool) (o : Option (Bool × U128)) : Prop :=
  match o with
  | none => an = bn ∧ U128.max < a+b
  | some (negative,v) => signedCoeff negative v.val = signedCoeff an a + signedCoeff bn b ∧
      (v.val = 0 → negative = (an && bn))

/-- Signed exact addition at a common exponent. A successful result has no
    cancellation or rounding error; zero sign follows round-to-nearest. -/
theorem combine_coefficients_spec (a b : U128) (an bn : Bool) :
    combine_coefficients a an b bn ⦃ r => coefficientPost a.val b.val an bn r ⦄ := by
  unfold combine_coefficients
  split
  next he =>
    subst bn
    have hs := U128.checked_add_bv_spec a b
    cases hc : U128.checked_add a b with
    | none =>
      rw [hc] at hs
      simp [lift,coefficientPost,hs]
    | some v =>
      rw [hc] at hs
      simp [lift,coefficientPost,hs.2.1]
      cases an <;> simp [signedCoeff] ; omega
  next he =>
    split
    next h =>
      have hlt : a.val < b.val := h
      apply WP.spec_bind (U128.sub_spec (x:=b) (y:=a) (by omega))
      intro v hv
      simp only [WP.spec_ok,coefficientPost]
      cases an <;> cases bn <;> simp_all [signedCoeff] <;> omega
    next h =>
      have hle : b.val ≤ a.val := Nat.le_of_not_gt (show ¬ a.val < b.val from h)
      split
      next hlt =>
        have hlt' : b.val < a.val := hlt
        apply WP.spec_bind (U128.sub_spec (x:=a) (y:=b) (by omega))
        intro v hv
        simp only [WP.spec_ok,coefficientPost]
        cases an <;> cases bn <;> simp_all [signedCoeff] <;> omega
      next hn =>
        have heq : a.val = b.val := by have hge : ¬ b.val < a.val := hn; omega
        cases an <;> cases bn <;> simp_all [coefficientPost,signedCoeff]

def signedScaled (a : BinaryParts) : Int := signedCoeff a.negative (a.coefficient.val*2^a.power.val)

def sumPost (a b : BinaryParts) (o : Option BinaryParts) : Prop :=
  match o with
  | none => True
  | some r => signedScaled r = signedScaled a + signedScaled b ∧
      r.power.val ≤ max a.power.val b.power.val ∧
      (r.coefficient.val = 0 → r.negative = (a.negative && b.negative))

private theorem aligned_sum (a b : BinaryParts) (v : U128) (power : U32)
    (an bn : Nat) (r : Bool × U128)
    (hc : coefficientPost an bn a.negative b.negative (some r))
    (ha : an*2^power.val = a.coefficient.val*2^a.power.val)
    (hb : bn*2^power.val = b.coefficient.val*2^b.power.val)
    (hp : power.val ≤ max a.power.val b.power.val) (hv : v = r.2) :
    sumPost a b (some ⟨r.1,v,power⟩) := by
  subst v
  obtain ⟨hval,hzero⟩ := hc
  refine ⟨?_,hp,hzero⟩
  unfold signedScaled
  dsimp only
  rw [← ha,← hb,signedCoeff_mul,signedCoeff_mul,signedCoeff_mul,hval,Int.add_mul]

/-- A successful alignment and sum represents the exact signed dyadic sum;
    refusal due to insufficient coefficient width is allowed. -/
theorem sum_binary_parts_spec (a b : BinaryParts) : sum_binary_parts a b ⦃ r => sumPost a b r ⦄ := by
  unfold sum_binary_parts
  split
  next haz =>
    have ha : a.coefficient.val = 0 := by simpa using congrArg (fun x : U128 => x.val) haz
    split
    next hbz =>
      have hb : b.coefficient.val = 0 := by simpa using congrArg (fun x : U128 => x.val) hbz
      cases h : a.negative <;> simp [h,sumPost,signedScaled,ha,hb,signedCoeff_zero]
    next hbz =>
      have hb : b.coefficient.val ≠ 0 := by intro hh; apply hbz; apply UScalar.eq_of_val_eq; simpa using hh
      simp [sumPost,signedScaled,ha,hb,signedCoeff_zero]
  next haz =>
    have ha : a.coefficient.val ≠ 0 := by intro hh; apply haz; apply UScalar.eq_of_val_eq; simpa using hh
    split
    next hbz =>
      have hb : b.coefficient.val = 0 := by simpa using congrArg (fun x : U128 => x.val) hbz
      simp [sumPost,signedScaled,ha,hb,signedCoeff_zero]
    next hbz =>
      split
      next h =>
        have hle : b.power.val ≤ a.power.val := h
        apply WP.spec_bind (U32.sub_spec hle)
        intro d hd
        apply WP.spec_bind (exact_scale_spec a.coefficient d)
        intro o ho
        cases o with
        | none => simp [sumPost]
        | some v =>
          simp only [scalePost,hd.1] at ho
          dsimp only
          apply WP.spec_bind (combine_coefficients_spec v b.coefficient a.negative b.negative)
          intro r hr
          cases r with
          | none => simp [sumPost]
          | some pair =>
            obtain ⟨negative,c⟩ := pair
            apply (WP.spec_ok _).mpr
            apply aligned_sum a b c b.power v.val b.coefficient.val (negative,c) hr _ rfl (Nat.le_max_right _ _) rfl
            rw [ho,← scale_factor _ _ _ hle]
      next h =>
        have hle : a.power.val ≤ b.power.val := by have hh : ¬ b.power.val ≤ a.power.val := h; omega
        apply WP.spec_bind (U32.sub_spec hle)
        intro d hd
        apply WP.spec_bind (exact_scale_spec b.coefficient d)
        intro o ho
        cases o with
        | none => simp [sumPost]
        | some v =>
          simp only [scalePost,hd.1] at ho
          dsimp only
          apply WP.spec_bind (combine_coefficients_spec a.coefficient v a.negative b.negative)
          intro r hr
          cases r with
          | none => simp [sumPost]
          | some pair =>
            obtain ⟨negative,c⟩ := pair
            apply (WP.spec_ok _).mpr
            apply aligned_sum a b c a.power a.coefficient.val v.val (negative,c) hr rfl _ (Nat.le_max_left _ _) rfl
            rw [ho,← scale_factor _ _ _ hle]

abbrev productSpec (a b out : BinaryParts) : Prop :=
  out.negative = (a.negative != b.negative) ∧
  ratioSpec (a.coefficient.val*b.coefficient.val) (a.power.val+b.power.val) 1
    out.coefficient.val (out.power.val+1072) out.power.val

private theorem coeffProductBound (a b : BinaryParts) (ha : validParts a) (hb : validParts b) :
    a.coefficient.val*b.coefficient.val ≤ U128.max := by
  have h := Nat.mul_le_mul ha.1 hb.1
  exact Nat.le_trans h (by rw [U128.max_eq]; decide)

/-- The actual product checker compares the exact product, at scale 2^-2148,
    with the signed candidate's rounding cell. -/
theorem certify_product_spec (a b out : BinaryParts) (ha : validParts a) (hb : validParts b)
    (ho : validParts out) : certify_product a b out ⦃ r => r = decide (productSpec a b out) ⦄ := by
  unfold certify_product
  split
  next h => simp [productSpec,show out.negative ≠ (a.negative != b.negative) by simpa using h]
  next h =>
    have hs : out.negative = (a.negative != b.negative) := by simpa using h
    apply WP.spec_bind (U128.mul_spec (coeffProductBound a b ha hb))
    intro n hn
    have hbnd := ha.2.1
    have hbnd' := hb.2.1
    have hobnd := ho.2.1
    apply WP.spec_bind (U32.add_spec (x:=a.power) (y:=b.power) (by scalar_tac))
    intro p hp
    apply WP.spec_bind (U32.add_spec (x:=out.power) (y:=1072#u32) (by scalar_tac))
    intro q hq
    apply WP.spec_mono (check_ratio_cell_spec n p 1#u128 out.coefficient q out.power)
    intro r hr
    rw [hr,hn,hp,hq]
    simp [productSpec,hs]

abbrev quotientSpec (a b out : BinaryParts) : Prop :=
  out.negative = (a.negative != b.negative) ∧
  ratioSpec a.coefficient.val (a.power.val+1076) b.coefficient.val
    out.coefficient.val (out.power.val+b.power.val) out.power.val

/-- Exact rational division, including rejection of a zero denominator. -/
theorem certify_quotient_spec (a b out : BinaryParts) (ha : validParts a) (hb : validParts b)
    (ho : validParts out) : certify_quotient a b out ⦃ r => r = decide (quotientSpec a b out) ⦄ := by
  unfold certify_quotient
  split
  next h => simp [quotientSpec,show out.negative ≠ (a.negative != b.negative) by simpa using h]
  next h =>
    have hs : out.negative = (a.negative != b.negative) := by simpa using h
    have hbnd := ha.2.1
    have hbnd' := hb.2.1
    have hobnd := ho.2.1
    apply WP.spec_bind (U32.add_spec (x:=a.power) (y:=1076#u32) (by scalar_tac))
    intro p hp
    apply WP.spec_bind (U32.add_spec (x:=out.power) (y:=b.power) (by scalar_tac))
    intro q hq
    apply WP.spec_mono (check_ratio_cell_spec a.coefficient p b.coefficient out.coefficient q out.power)
    intro r hr
    rw [hr,hp,hq]
    simp [quotientSpec,hs]

abbrev squareRootSpec (a out : BinaryParts) : Prop :=
  (a.negative = false ∨ a.coefficient.val = 0) ∧ a.negative = out.negative ∧
  rootSpec a.coefficient.val (a.power.val+1078) out.coefficient.val out.power.val

private theorem root_tail (a out : BinaryParts) (ha : validParts a)
    (hn : a.negative = false ∨ a.coefficient.val = 0) :
    (if a.negative != out.negative then ok false else do
      let p ← a.power + 1078#u32
      check_root_cell a.coefficient p out.coefficient out.power) ⦃ r => r = decide (squareRootSpec a out) ⦄ := by
  split
  next h => simp [squareRootSpec,show a.negative ≠ out.negative by simpa using h]
  next h =>
    have hs : a.negative = out.negative := by simpa using h
    have hbnd := ha.2.1
    apply WP.spec_bind (U32.add_spec (x:=a.power) (y:=1078#u32) (by scalar_tac))
    intro p hp
    apply WP.spec_mono (check_root_cell_spec a.coefficient p out.coefficient out.power)
    intro r hr
    rw [hr,hp]
    have hn' : out.negative = false ∨ a.coefficient.val = 0 := by simpa only [hs] using hn
    simp [squareRootSpec,hs,hn']

/-- For nonnegative inputs (including both signed zeros), check squared
    midpoints; no approximate square root is needed in the checker. -/
theorem certify_root_spec (a out : BinaryParts) (ha : validParts a) :
    certify_root a out ⦃ r => r = decide (squareRootSpec a out) ⦄ := by
  unfold certify_root
  split
  next h =>
    split
    next hn =>
      have hc : a.coefficient.val ≠ 0 := by simpa using hn
      simp [squareRootSpec,h,hc]
    next hn =>
      exact root_tail a out ha (Or.inr (by simpa using hn))
  next h => exact root_tail a out ha (Or.inl (by simpa using h))

theorem signedScaled_abs (a : BinaryParts) : (signedScaled a).natAbs = a.coefficient.val*2^a.power.val := by
  cases h : a.negative <;> simp only [signedScaled,signedCoeff,h,Bool.false_eq_true,ite_false,ite_true,Int.natAbs_neg,Int.natAbs_natCast]

theorem signedScaled_zero_iff (a : BinaryParts) : signedScaled a = 0 ↔ a.coefficient.val = 0 := by
  constructor
  · intro h
    have hh := signedScaled_abs a
    rw [h] at hh
    have hp : 0 < 2^a.power.val := Nat.pow_pos (by decide)
    exact (Nat.mul_eq_zero.mp hh.symm).resolve_right (Nat.ne_of_gt hp)
  · intro h; simp [signedScaled,h,signedCoeff_zero]

def signedCell (exact : Int) (zeroSign : Bool) (out : BinaryParts) (inputShift outputShift : Nat) : Prop :=
  signedCoeff out.negative exact.natAbs = exact ∧
  (exact = 0 → out.negative = zeroSign) ∧
  between (exact.natAbs*2^inputShift)
    (lowerCell out.coefficient.val out.power.val*2^(out.power.val+outputShift))
    (upperCell out.coefficient.val*2^(out.power.val+outputShift))
    (decide (out.coefficient.val % 2 = 0))

private theorem signedCell_of_ratio (v out : BinaryParts) (exact : Int) (zeroSign : Bool)
    (inputShift outputShift : Nat) (h : signedScaled v = exact)
    (hz : v.coefficient.val = 0 → v.negative = zeroSign)
    (hs : v.negative = out.negative)
    (hr : ratioSpec v.coefficient.val (v.power.val+inputShift) 1 out.coefficient.val
      (out.power.val+outputShift) out.power.val) : signedCell exact zeroSign out inputShift outputShift := by
  have habs : exact.natAbs = v.coefficient.val*2^v.power.val := by rw [← h,signedScaled_abs]
  refine ⟨?_,?_,?_⟩
  · rw [habs,← hs,← h]; rfl
  · intro he
    rw [← hs]
    apply hz
    exact (signedScaled_zero_iff v).mp (h.trans he)
  · rw [habs,Nat.mul_assoc,← Nat.pow_add]
    simpa using hr.2.2.2

/-- Accepted native sums enclose the exact signed sum in the candidate's
    tie-aware rounding cell. Rejections due to alignment are permitted. -/
theorem certify_sum_spec (a b out : BinaryParts) (ha : validParts a) (hb : validParts b) :
    certify_sum a b out ⦃ r => r = true → signedCell (signedScaled a+signedScaled b)
      (a.negative && b.negative) out 2 0 ⦄ := by
  unfold certify_sum
  apply WP.spec_bind (sum_binary_parts_spec a b)
  intro o h
  cases o with
  | none => simp
  | some v =>
    obtain ⟨hv,hp,hz⟩ := h
    dsimp only
    split
    next h => simp
    next h =>
      have hs : v.negative = out.negative := by simpa using h
      have hbnd := ha.2.1
      have hbnd' := hb.2.1
      have hpb : v.power.val ≤ 2045 := le_trans hp (max_le hbnd hbnd')
      apply WP.spec_bind (U32.add_spec (x:=v.power) (y:=2#u32) (by scalar_tac))
      intro p hp'
      apply WP.spec_mono (check_ratio_cell_spec v.coefficient p 1#u128 out.coefficient out.power out.power)
      intro r hr he
      have hh := hr.symm.trans he
      have hh' := of_decide_eq_true hh
      simp only [hp',show (1#u128).val = 1 by decide,show (2#u32).val = 2 by decide] at hh'
      exact signedCell_of_ratio v out _ _ 2 0 hv hz hs (by simpa using hh')

theorem signedCoeff_product (an bn : Bool) (a b : Nat) :
    signedCoeff (an != bn) (a*b) = signedCoeff an a * signedCoeff bn b := by
  cases an <;> cases bn <;> simp [signedCoeff]

set_option exponentiation.threshold 2048 in
/-- The FMA checker uses an exact product and aligned exact sum before
    checking one rounding cell; there is no intermediate rounding. -/
theorem certify_fused_spec (a b c out : BinaryParts) (ha : validParts a) (hb : validParts b)
    (hc : validParts c) (ho : validParts out) : certify_fused a b c out ⦃ r => r = true →
      signedCell (signedScaled a * signedScaled b + signedScaled c * (2^1074 : Int))
        ((a.negative != b.negative) && c.negative) out 0 1072 ⦄ := by
  unfold certify_fused
  have ha' := ha.2.1
  have hb' := hb.2.1
  have hc' := hc.2.1
  have ho' := ho.2.1
  apply WP.spec_bind (U128.mul_spec (coeffProductBound a b ha hb))
  intro n hn
  apply WP.spec_bind (U32.add_spec (x:=a.power) (y:=b.power) (by scalar_tac))
  intro p hp
  apply WP.spec_bind (U32.add_spec (x:=c.power) (y:=1074#u32) (by scalar_tac))
  intro q hq
  let ab : BinaryParts := ⟨a.negative != b.negative,n,p⟩
  let cc : BinaryParts := { c with power := q }
  have hab : signedScaled ab = signedScaled a * signedScaled b := by
    dsimp [signedScaled,ab]
    rw [hn,hp,Nat.pow_add,← Nat.mul_mul_mul_comm,signedCoeff_product]
  have hcc : signedScaled cc = signedScaled c * (2^1074 : Int) := by
    dsimp [signedScaled,cc]
    rw [hq,show (1074#u32).val = 1074 by decide,Nat.pow_add,← Nat.mul_assoc,signedCoeff_mul]
    rw [Int.natCast_pow]
    rfl
  apply WP.spec_bind (sum_binary_parts_spec ab cc)
  intro o hs
  cases o with
  | none => exact (WP.spec_ok _).mpr (by intro h; cases h)
  | some v =>
    obtain ⟨hv,_,hz⟩ := hs
    dsimp only
    split
    next h => simp
    next h =>
      have hsign : v.negative = out.negative := by simpa using h
      apply WP.spec_bind (U32.add_spec (x:=out.power) (y:=1072#u32) (by scalar_tac))
      intro e he
      apply WP.spec_mono (check_ratio_cell_spec v.coefficient v.power 1#u128 out.coefficient e out.power)
      intro r hr ht
      have hh := of_decide_eq_true (hr.symm.trans ht)
      simp only [he,show (1#u128).val = 1 by decide,show (1072#u32).val = 1072 by decide] at hh
      rw [hab,hcc] at hv
      exact signedCell_of_ratio v out _ _ 0 1072 hv hz hsign (by simpa using hh)

end AxiomADResearch.NativeBinary64Arithmetic
