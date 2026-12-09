import NativeDescriptorProof
import NativeProductionTextGateProof
import NativeReceiptBinding
import NativeBinary64Refinement

/-! Compose the admitted packet, exact IEEE interpretation, output layout,
    and certificate release. This is a raw-word guarantee. Rust/OS transport,
    public descriptor projection, and float intrinsics are explicit boundaries. -/
namespace AxiomADResearch.NativePublicResultProof
open Aeneas Aeneas.Std NativeCertifiedRequest NativeCertifiedGate NativeCertifiedText
open NativeArithmeticTrace NativeScalarGraphReal NativeScalarGraphCompiler NativeOutputBudget
open NativeBinary64Refinement NativeSignedError NativeExecutableBudget NativeBinary64Rounding
open NativeBinary64Cells NativeBinary64OperationRounding NativeBinary64Arithmetic NativeNegateWord
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2048
set_option linter.unusedSimpArgs false

theorem ieee_word_roundtrip (w : U64) : Binary64Certificate.toBits (fields w) = w.val :=
  Binary64Certificate.bits_roundtrip _

theorem ieee_decode_finite (w : U64) : (Binary64Certificate.decode (fields w)).isSome = true ↔ finite w := by
  rw [Binary64Certificate.finite_iff]
  rfl

theorem ieee_decode_wordRat (w : U64) (h : finite w) :
    Binary64Certificate.decode (fields w) = some (wordRat w.val) := by
  have he : magnitudeIndex w.val / fractionUnit = w.val / fractionUnit % 2048 := by
    unfold magnitudeIndex fractionUnit
    omega
  have hf : magnitudeIndex w.val % fractionUnit = w.val % fractionUnit := by
    unfold magnitudeIndex fractionUnit
    omega
  have hfinite : w.val / 4503599627370496 % 2048 ≠ 2047 := h
  unfold Binary64Certificate.decode fields Binary64Certificate.fromBits
  dsimp only
  simp only [hfinite, ite_false]
  congr 1
  unfold Binary64Certificate.magnitude wordRat wordScaled signedCoeff indexMagnitude indexCoeff indexPower
  rw [he,hf]
  unfold fractionUnit
  by_cases hs : 9223372036854775808 ≤ w.val
  · simp only [hs, decide_true, ite_true, Int.cast_neg, Int.cast_natCast, neg_div]
    congr 1
    by_cases hz : w.val / 4503599627370496 % 2048 = 0
    · simp [hz]
    · simp only [hz, ite_false, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hn : w.val / 4503599627370496 % 2048 = (w.val / 4503599627370496 % 2048 - 1) + 1 := by omega
      conv_lhs => rw [hn, pow_succ]
      rw [show (1075:Nat) = 1074+1 by decide, pow_succ]
      ring
  · simp only [hs, decide_false, Bool.false_eq_true, ite_false, Int.cast_natCast]
    by_cases hz : w.val / 4503599627370496 % 2048 = 0
    · simp [hz]
    · simp only [hz, ite_false, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hn : w.val / 4503599627370496 % 2048 = (w.val / 4503599627370496 % 2048 - 1) + 1 := by omega
      conv_lhs => rw [hn, pow_succ]
      rw [show (1075:Nat) = 1074+1 by decide, pow_succ]
      ring

theorem ieee_decode_real (w : U64) (h : finite w) :
    ∃ q : ℚ, Binary64Certificate.decode (fields w) = some q ∧ (q : ℝ) = wordReal w.val :=
  ⟨wordRat w.val, ieee_decode_wordRat w h, wordRat_cast _⟩


/-- The mathematical decoder of the actual returned word, not a separately
rounded candidate, is bounded by the certified exact rational radius. -/
def PointPost {k : Nat} (r : NativeShapedTape.Request k) (x d : Env k) (tol : ℚ)
    (c : Coordinate k) (w : U64) (e : ℚ) : Prop :=
  ∃ q : ℚ, Binary64Certificate.decode (fields w) = some q ∧
    |(q : ℝ)-c.meaning r x d| ≤ (e : ℝ) ∧ 0 ≤ e ∧ e ≤ tol

theorem batch_point {k : Nat} (r : NativeShapedTape.Request k) (x d : Env k) (tol : ℚ)
    (cs : List (Coordinate k)) (ws : List U64) (rs : List ℚ)
    (h : BatchPost r x d tol cs ws rs) (i : Nat) (c : Coordinate k) (w : U64) (e : ℚ)
    (hc : cs[i]? = some c) (hw : ws[i]? = some w) (he : rs[i]? = some e) :
    PointPost r x d tol c w e := by
  induction cs generalizing ws rs i with
  | nil => simp at hc
  | cons c' cs ih =>
    cases ws with
    | nil => simp at hw
    | cons w' ws =>
      cases rs with
      | nil => simp at he
      | cons e' rs =>
        simp only [BatchPost] at h
        cases i with
        | zero =>
          simp at hc hw he
          subst c; subst w; subst e
          obtain ⟨q,hq,hqr⟩ := ieee_decode_real w' h.1
          refine ⟨q,hq,?_,?_,h.2.2.1⟩
          · rw [hqr]; exact h.2.1
          · exact_mod_cast (abs_nonneg _).trans h.2.1
        | succ i => exact ih ws rs h.2.2.2 i (by simpa using hc) (by simpa using hw) (by simpa using he)

theorem batch_take {k : Nat} (r : NativeShapedTape.Request k) (x d : Env k) (tol : ℚ)
    (cs : List (Coordinate k)) (ws : List U64) (rs : List ℚ)
    (h : BatchPost r x d tol cs ws rs) (n : Nat) :
    BatchPost r x d tol (cs.take n) (ws.take n) (rs.take n) := by
  induction n generalizing cs ws rs with
  | zero => simp [BatchPost]
  | succ n ih =>
    cases cs <;> cases ws <;> cases rs <;> simp [BatchPost] at h ⊢
    exact ⟨h.1,h.2.1,h.2.2.1,ih _ _ _ h.2.2.2⟩

theorem batch_drop {k : Nat} (r : NativeShapedTape.Request k) (x d : Env k) (tol : ℚ)
    (cs : List (Coordinate k)) (ws : List U64) (rs : List ℚ)
    (h : BatchPost r x d tol cs ws rs) (n : Nat) :
    BatchPost r x d tol (cs.drop n) (ws.drop n) (rs.drop n) := by
  induction n generalizing cs ws rs with
  | zero => simpa using h
  | succ n ih =>
    cases cs <;> cases ws <;> cases rs <;> simp [BatchPost] at h ⊢
    exact ih _ _ _ h.2.2.2

/-- The production coordinate projection has the layout used by Rust. -/
theorem active_slots_length (n : Nat) (gs : List GroupSpec) :
    (activeSlots n gs).length = ((gs.filter (·.active)).flatMap GroupSpec.words).length := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih => cases h : g.active <;> simp [activeSlots,h,ih]

theorem projection_length (r : PublicRequest) :
    r.projection.length = 1+2*((r.inputs.filter (·.active)).flatMap GroupSpec.words).length := by
  simp [PublicRequest.projection,active_slots_length]; omega

/-- Authenticity of a typed receipt follows from the actual gate text when
    the Rust transport and radius assembly preserve that text's fields.
    These two equalities are explicit integration premises. -/
theorem text_receipt_authentic {R : Type} (decodeRadius : R → ℚ)
    (xs : List Nat) (producer : Producer) (receipt : Receipt) (s : String)
    (pairs : List (Nat × Nat)) (c : native_guards.CertificateReceipt R)
    (hc : certifyPacket xs producer = some receipt)
    (he : encodeReceipt receipt.echo receipt.radii = some s)
    (hp : NativeTextCodecProof.parseReceiptLine xs s = some pairs)
    (hEcho : c.echo.val.map (·.val) = xs)
    (hRadius : c.radii.val.map decodeRadius = pairs.map (fun p => mkRat (Int.ofNat p.1) p.2)) :
    NativeReceiptBinding.authentic decodeRadius c := by
  obtain ⟨_,ps,hps,hr⟩ := NativeProductionTextGateProof.certified_receipt_text_sound xs producer receipt s hc he
  have hEq : pairs = ps := Option.some.inj (hp.symm.trans hps)
  exact ⟨producer,receipt,by simpa [hEcho] using hc, hRadius.trans (hEq ▸ hr)⟩

/-- Composition with the actual extracted Rust release function: the
    decoded request is the specified packet, not an existentially different
    one. All words and radii have the same ordering as in the admitted graph. -/
theorem release_exact_packet {P R : Type} (inst : native_guards.ReceiptProvider P R) (provider : P)
    (packet : Words) (observed : alloc.vec.Vec U64) (decodeRadius : R → ℚ) (expected : Packet)
    (hpacket : decode (packet.val.map (·.val)) = some expected)
    (horacle : inst.certificate provider packet ⦃ r => ∀ c, r = some c → NativeReceiptBinding.authentic decodeRadius c ⦄) :
    native_guards.release_certified_words inst provider packet observed ⦃ r => ∀ result, r = some result →
      result.observed = observed ∧ result.observed.val = expected.observed ∧
      ∃ (p : Prepared expected.request.flat.length), Bound expected.request p ∧
      BatchPost p.model (prefixEnv p.inputs expected.request.flat.length)
        (prefixEnv p.directions expected.request.flat.length) expected.request.tolerance
        p.coordinates result.observed.val (result.radii.val.map decodeRadius) ⦄ := by
  apply WP.spec_mono (NativeReceiptBinding.release_certified_words_spec inst provider packet observed decodeRadius horacle)
  intro r hr result hresult
  obtain ⟨hobs,actual,p,hd,hb,hw,hs⟩ := hr result hresult
  have he : actual = expected := Option.some.inj (hd.symm.trans hpacket)
  subst actual
  exact ⟨hobs,hw,p,hb,hs⟩

/-- Per-index IEEE error guarantee for the exact expected request, with
    value and gradient prefix and HVP suffix kept aligned. -/
theorem release_exact_packet_pointwise {P R : Type} (inst : native_guards.ReceiptProvider P R) (provider : P)
    (packet : Words) (observed : alloc.vec.Vec U64) (decodeRadius : R → ℚ) (expected : Packet)
    (hpacket : decode (packet.val.map (·.val)) = some expected)
    (horacle : inst.certificate provider packet ⦃ r => ∀ c, r = some c → NativeReceiptBinding.authentic decodeRadius c ⦄) :
    native_guards.release_certified_words inst provider packet observed ⦃ r => ∀ result, r = some result →
      result.observed = observed ∧ result.observed.val = expected.observed ∧
      ∃ (p : Prepared expected.request.flat.length), Bound expected.request p ∧
      p.coordinates.length = expected.request.projection.length ∧
      result.observed.val.length = (result.radii.val.map decodeRadius).length ∧
      ∀ (i : Nat) c w e, p.coordinates[i]? = some c → result.observed.val[i]? = some w →
        (result.radii.val.map decodeRadius)[i]? = some e →
        PointPost p.model (prefixEnv p.inputs expected.request.flat.length)
          (prefixEnv p.directions expected.request.flat.length) expected.request.tolerance c w e ⦄ := by
  apply WP.spec_mono (release_exact_packet inst provider packet observed decodeRadius expected hpacket horacle)
  intro r hr result he
  obtain ⟨ho,hw,p,hb,hs⟩ := hr result he
  have hl := batch_lengths _ _ _ _ _ _ _ hs
  refine ⟨ho,hw,p,hb,bound_coordinates _ _ hb,hl.2,?_⟩
  intro i c w e hc hword he
  exact batch_point _ _ _ _ _ _ _ hs i c w e hc hword he


/-- The gate's entire admitted result can be split without dropping or
    reordering a radius; the gradient API retains the value/gradient prefix. -/
theorem release_partition {P R : Type} (inst : native_guards.ReceiptProvider P R) (provider : P)
    (packet : Words) (observed : alloc.vec.Vec U64) (decodeRadius : R → ℚ) (expected : Packet)
    (hpacket : decode (packet.val.map (·.val)) = some expected)
    (horacle : inst.certificate provider packet ⦃ r => ∀ c, r = some c → NativeReceiptBinding.authentic decodeRadius c ⦄) :
    native_guards.release_certified_words inst provider packet observed ⦃ r => ∀ result, r = some result →
      ∃ (p : Prepared expected.request.flat.length), Bound expected.request p ∧
      let n := ((expected.request.inputs.filter (·.active)).flatMap GroupSpec.words).length
      let rs := result.radii.val.map decodeRadius
      result.observed.val.length = 1+2*n ∧ rs.length = 1+2*n ∧
      BatchPost p.model (prefixEnv p.inputs expected.request.flat.length)
        (prefixEnv p.directions expected.request.flat.length) expected.request.tolerance
        (p.coordinates.take (1+n)) (result.observed.val.take (1+n)) (rs.take (1+n)) ∧
      BatchPost p.model (prefixEnv p.inputs expected.request.flat.length)
        (prefixEnv p.directions expected.request.flat.length) expected.request.tolerance
        (p.coordinates.drop (1+n)) (result.observed.val.drop (1+n)) (rs.drop (1+n)) ⦄ := by
  apply WP.spec_mono (release_exact_packet inst provider packet observed decodeRadius expected hpacket horacle)
  intro r hr result he
  obtain ⟨_,_,p,hb,hs⟩ := hr result he
  have hl := batch_lengths _ _ _ _ _ _ _ hs
  have hc := (bound_coordinates _ _ hb).trans (projection_length expected.request)
  refine ⟨p,hb,hl.1.symm.trans hc,hl.2.symm.trans (hl.1.symm.trans hc),?_,?_⟩
  · exact batch_take _ _ _ _ _ _ _ hs _
  · exact batch_drop _ _ _ _ _ _ _ hs _

/-- Explicit delivery contract for the outer adapter. The transport must
    deliver the actual gate text and preserve every numeric field. No
    correctness of the native evaluator is assumed. -/
def Delivered {R : Type} (xs : List Nat) (decodeRadius : R → ℚ) (c : native_guards.CertificateReceipt R) : Prop :=
  ∃ (producer : Producer) (receipt : Receipt) (s : String) (pairs : List (Nat × Nat)),
    certifyPacket xs producer = some receipt ∧
    encodeReceipt receipt.echo receipt.radii = some s ∧
    NativeTextCodecProof.parseReceiptLine xs s = some pairs ∧
    c.echo.val.map (·.val) = xs ∧
    c.radii.val.map decodeRadius = pairs.map (fun p => mkRat (Int.ofNat p.1) p.2)

theorem delivered_authentic {R : Type} (xs : List Nat) (decodeRadius : R → ℚ) (c : native_guards.CertificateReceipt R)
    (h : Delivered xs decodeRadius c) : NativeReceiptBinding.authentic decodeRadius c := by
  obtain ⟨producer,receipt,s,pairs,hc,he,hp,hecho,hrad⟩ := h
  exact text_receipt_authentic decodeRadius xs producer receipt s pairs c hc he hp hecho hrad

/-- End-to-end conditional theorem: real packet codec, real gate and receipt
    codec, extracted Rust release, exact IEEE interpretation, per-lane bound.
    The remaining premise is an explicit typed-packet and delivery contract,
    not an assumption that the native numerical AD result is correct. -/
theorem release_from_delivered_text {P R : Type} (inst : native_guards.ReceiptProvider P R) (provider : P)
    (packet : Words) (observed : alloc.vec.Vec U64) (decodeRadius : R → ℚ) (expected : Packet)
    (hpacket : packet.val.map (·.val) = encode expected)
    (hg : ∀ g ∈ expected.request.groups, g.valid = true ∧ g.words.length ≤ 24)
    (hn : expected.request.inputs.length + expected.request.literals.length ≤ 24)
    (ho : expected.request.ops.length ≤ 12)
    (hr : ∀ row ∈ expected.request.ops, row.length = 3)
    (ht : expected.request.toleranceDen ≠ 0)
    (hw : expected.observed.length ≤ 49)
    (htransport : inst.certificate provider packet ⦃ r => ∀ c, r = some c → Delivered (packet.val.map (·.val)) decodeRadius c ⦄) :
    native_guards.release_certified_words inst provider packet observed ⦃ r => ∀ result, r = some result →
      result.observed = observed ∧ result.observed.val = expected.observed ∧
      ∃ (p : Prepared expected.request.flat.length), Bound expected.request p ∧
      p.coordinates.length = expected.request.projection.length ∧
      result.observed.val.length = (result.radii.val.map decodeRadius).length ∧
      ∀ (i : Nat) c w e, p.coordinates[i]? = some c → result.observed.val[i]? = some w →
        (result.radii.val.map decodeRadius)[i]? = some e →
        PointPost p.model (prefixEnv p.inputs expected.request.flat.length)
          (prefixEnv p.directions expected.request.flat.length) expected.request.tolerance c w e ⦄ := by
  have hd : decode (packet.val.map (·.val)) = some expected := by
    rw [hpacket]
    exact NativeProductionPacketProof.decode_encode_complete expected hg hn ho hr ht hw
  have ha := WP.spec_mono htransport (fun r h c hc => delivered_authentic _ _ c (h c hc))
  exact release_exact_packet_pointwise inst provider packet observed decodeRadius expected hd ha

end AxiomADResearch.NativePublicResultProof
