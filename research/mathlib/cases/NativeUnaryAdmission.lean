module
public import NativeUnaryReference

@[expose] public section

namespace AxiomADResearch.NativeUnaryAdmission

/-- The IEEE binary64 fields, as extracted from a 64-bit bit pattern. The
    field types rule out invalid exponent and significand widths. -/
structure Fields where
  negative : Bool
  exponent : Fin 2048
  fraction : Fin 4503599627370496

/-- Extract the IEEE fields from an unsigned 64-bit word. This is the
    mathematical counterpart of Rust's `f64::to_bits` representation. -/
def fromBits (v : Fin 18446744073709551616) : Fields :=
  ⟨decide (9223372036854775808 ≤ v.val),
    ⟨v.val / 4503599627370496 % 2048,Nat.mod_lt _ (by decide)⟩,
    ⟨v.val % 4503599627370496,Nat.mod_lt _ (by decide)⟩⟩

def toBits (b : Fields) : Nat :=
  (if b.negative then 9223372036854775808 else 0)+
    b.exponent.val*4503599627370496+b.fraction.val

theorem bits_roundtrip (v : Fin 18446744073709551616) : toBits (fromBits v) = v.val := by
  have hv := v.isLt
  unfold toBits fromBits
  dsimp only
  by_cases h : 9223372036854775808 ≤ v.val <;> simp [h] <;> omega

/-- Exact rational interpretation. NaNs and infinities are rejected; signed
    zeros intentionally share the same exact-real interpretation. -/
def magnitude (b : Fields) : ℚ :=
  if b.exponent.val = 0 then (b.fraction.val : ℚ) / 2^1074
  else ((4503599627370496 + b.fraction.val : Nat) : ℚ) * 2^b.exponent.val / 2^1075

def decode (b : Fields) : Option ℚ :=
  if b.exponent.val = 2047 then none
  else some (if b.negative then -magnitude b else magnitude b)

theorem finite_iff (b : Fields) : (decode b).isSome = true ↔ b.exponent.val ≠ 2047 := by
  by_cases h : b.exponent.val = 2047 <;> simp [decode,h]

theorem nonfinite (b : Fields) (h : b.exponent.val = 2047) : decode b = none := by
  simp [decode,h]

theorem signed_zero (b : Fields) (he : b.exponent.val = 0) (hf : b.fraction.val = 0) :
    decode b = some 0 := by simp [decode,magnitude,he,hf]

theorem positive_subnormal (b : Fields) (hs : b.negative = false) (he : b.exponent.val = 0) :
    decode b = some ((b.fraction.val : ℚ)/2^1074) := by simp [decode,magnitude,hs,he]

theorem positive_normal (b : Fields) (hs : b.negative = false)
    (he : b.exponent.val ≠ 0) (hf : b.exponent.val ≠ 2047) :
    decode b = some (((4503599627370496 + b.fraction.val : Nat) : ℚ)*2^b.exponent.val/2^1075) := by
  simp [decode,magnitude,hs,he,hf]

open RationalQuadrature ScalarJetReference NativeUnaryReference

/-- Reject values outside the wire word before decoding, rather than truncate. -/
def decodeWord (word : Nat) : Option ℚ :=
  if h : word < 18446744073709551616 then decode (fromBits ⟨word,h⟩) else none

theorem decode_word_sound (word : Nat) (x : ℚ) (h : decodeWord word = some x) :
    ∃ hp : word < 18446744073709551616, decode (fromBits ⟨word,hp⟩) = some x := by
  unfold decodeWord at h
  split at h
  next hp => exact ⟨hp,h⟩
  next _ => contradiction

/-- Relative tolerance uses a lower bound for |exact|, not the native result. -/
def magnitudeLower (b : Interval) : ℚ := max 0 (max b.lo (-b.hi))

theorem magnitude_lower_sound (b : Interval) (x : ℝ) (h : Encloses b x) :
    (magnitudeLower b:ℝ) ≤ |x| := by
  unfold magnitudeLower
  push_cast
  exact max_le (abs_nonneg _) (max_le (h.1.trans (le_abs_self _)) ((neg_le_neg h.2).trans (neg_le_abs _)))

def within (b : Interval) (y atol rtol : ℚ) : Bool :=
  decide (0 ≤ atol ∧ 0 ≤ rtol ∧
    max |y-b.lo| |y-b.hi| ≤ atol+rtol*magnitudeLower b)

theorem within_sound (b : Interval) (x : ℝ) (y atol rtol : ℚ)
    (h : Encloses b x) (hc : within b y atol rtol = true) :
    |(y:ℝ)-x| ≤ (atol:ℝ)+(rtol:ℝ)*|x| := by
  obtain ⟨_,hr,he⟩ := of_decide_eq_true hc
  have hr' : 0 ≤ (rtol:ℝ) := by exact_mod_cast hr
  have hmax : max |(y:ℝ)-(b.lo:ℝ)| |(y:ℝ)-(b.hi:ℝ)| ≤ (atol:ℝ)+(rtol:ℝ)*(magnitudeLower b:ℝ) := by exact_mod_cast he
  have hl := (le_max_left |(y:ℝ)-(b.lo:ℝ)| |(y:ℝ)-(b.hi:ℝ)|).trans hmax
  have hu := (le_max_right |(y:ℝ)-(b.lo:ℝ)| |(y:ℝ)-(b.hi:ℝ)|).trans hmax
  have ht := add_le_add_left (mul_le_mul_of_nonneg_left (magnitude_lower_sound b x h) hr') (atol:ℝ)
  rw [abs_le] at hl hu ⊢
  constructor <;> linarith only [h.1,h.2,hl.1,hl.2,hu.1,hu.2,ht]

structure Call (α : Type) where
  x : α
  dx : α
  seed : α
  dseed : α
  deriving Repr

structure Result4 (α : Type) where
  value : α
  jvp : α
  gradient : α
  hvp : α
  deriving Repr

def decodeCall (c : Call Nat) : Option (Call ℚ) := do
  pure ⟨← decodeWord c.x, ← decodeWord c.dx, ← decodeWord c.seed, ← decodeWord c.dseed⟩

def decodeResult (r : Result4 Nat) : Option (Result4 ℚ) := do
  pure ⟨← decodeWord r.value, ← decodeWord r.jvp, ← decodeWord r.gradient, ← decodeWord r.hvp⟩

/-- Independent local interval propagation, including a changing reverse seed. -/
def contract (b : ScalarJet Interval) (c : Call ℚ) : Result4 Interval :=
  ⟨b.value,scale c.dx b.first,scale c.seed b.first,
   plus (scale c.dseed b.first) (scale (c.seed*c.dx) b.second)⟩

noncomputable def target (o : Op) (c : Call ℚ) : Result4 ℝ :=
  let x := (c.x:ℝ)
  let f := denote o
  ⟨f x, (c.dx:ℝ)*deriv f x, (c.seed:ℝ)*deriv f x,
    (c.dseed:ℝ)*deriv f x + (c.seed:ℝ)*(c.dx:ℝ)*deriv (deriv f) x⟩

def Contains4 (b : Result4 Interval) (t : Result4 ℝ) : Prop :=
  Encloses b.value t.value ∧ Encloses b.jvp t.jvp ∧ Encloses b.gradient t.gradient ∧ Encloses b.hvp t.hvp

theorem contract_sound (o : Op) (c : Call ℚ) (b : ScalarJet Interval) (n : ℕ)
    (h : reference o c.x n = some b) : Contains4 (contract b c) (target o c) := by
  obtain ⟨hv,hb⟩ := reference_sound o c.x n b h
  have hj := unary_jet o c.x hv
  have hs : deriv (denote o) c.x = slope o c.x := hj.first_deriv.deriv
  have hc : deriv (deriv (denote o)) c.x = curvature o c.x := hj.second_deriv.deriv
  unfold Contains4 target contract
  dsimp only
  rw [hs,hc]
  refine ⟨hb.1,scale_sound _ _ _ hb.2.1,scale_sound _ _ _ hb.2.1,?_⟩
  have he := plus_sound _ _ _ _ (scale_sound c.dseed _ _ hb.2.1) (scale_sound (c.seed*c.dx) _ _ hb.2.2)
  simpa only [Rat.cast_mul] using he

def within4 (b : Result4 Interval) (r : Result4 ℚ) (atol rtol : ℚ) : Bool :=
  within b.value r.value atol rtol && within b.jvp r.jvp atol rtol &&
  within b.gradient r.gradient atol rtol && within b.hvp r.hvp atol rtol

def Error4 (r : Result4 ℚ) (t : Result4 ℝ) (atol rtol : ℚ) : Prop :=
  |(r.value:ℝ)-t.value| ≤ (atol:ℝ)+(rtol:ℝ)*|t.value| ∧
  |(r.jvp:ℝ)-t.jvp| ≤ (atol:ℝ)+(rtol:ℝ)*|t.jvp| ∧
  |(r.gradient:ℝ)-t.gradient| ≤ (atol:ℝ)+(rtol:ℝ)*|t.gradient| ∧
  |(r.hvp:ℝ)-t.hvp| ≤ (atol:ℝ)+(rtol:ℝ)*|t.hvp|

theorem within4_sound (b : Result4 Interval) (r : Result4 ℚ) (t : Result4 ℝ) (atol rtol : ℚ)
    (hb : Contains4 b t) (h : within4 b r atol rtol = true) : Error4 r t atol rtol := by
  simp only [within4,Bool.and_eq_true_iff] at h
  exact ⟨within_sound _ _ _ _ _ hb.1 h.1.1.1,within_sound _ _ _ _ _ hb.2.1 h.1.1.2,
    within_sound _ _ _ _ _ hb.2.2.1 h.1.2,within_sound _ _ _ _ _ hb.2.2.2 h.2⟩

/-- Offline translation validation for one actual finite binary64 call. The
    explicit magnitude and precision limits are resource policies, not
    mathematical domain limitations of the operations. -/
def checkCall (o : Op) (c : Call Nat) (r : Result4 Nat) (n : ℕ) (atol rtol : ℚ) : Bool :=
  match decodeCall c, decodeResult r with
  | some a, some out =>
    if n ≤ 64 && |a.x| ≤ 64 then
      match reference o a.x n with
      | some b => within4 (contract b a) out atol rtol
      | none => false
    else false
  | _,_ => false

theorem check_call_sound (o : Op) (c : Call Nat) (r : Result4 Nat) (n : ℕ) (atol rtol : ℚ)
    (h : checkCall o c r n atol rtol = true) :
    ∃ a out, decodeCall c = some a ∧ decodeResult r = some out ∧ valid o a.x ∧ Error4 out (target o a) atol rtol := by
  unfold checkCall at h
  split at h
  next a out ha hr =>
    split at h
    next _ =>
      split at h
      next b hb =>
        exact ⟨a,out,ha,hr,(reference_sound _ _ _ _ hb).1,within4_sound _ _ _ _ _ (contract_sound _ _ _ _ hb) h⟩
      next _ => contradiction
    next _ => contradiction
  next _ => contradiction

/-- The dedicated first-order executor does not compute curvature. Its
    validation compares only value and parameter gradient (unit seed). -/
def checkGradient (o : Op) (x y g n : Nat) (atol rtol : ℚ) : Bool :=
  match decodeWord x,decodeWord y,decodeWord g with
  | some a,some v,some d =>
    if n ≤ 64 && |a| ≤ 64 then
      match reference o a n with
      | some b => within b.value v atol rtol && within b.first d atol rtol
      | none => false
    else false
  | _,_,_ => false

theorem check_gradient_sound (o : Op) (x y g n : Nat) (atol rtol : ℚ)
    (h : checkGradient o x y g n atol rtol = true) :
    ∃ a v d, decodeWord x = some a ∧ decodeWord y = some v ∧ decodeWord g = some d ∧ valid o a ∧
      |(v:ℝ)-denote o a| ≤ (atol:ℝ)+(rtol:ℝ)*|denote o a| ∧
      |(d:ℝ)-deriv (denote o) a| ≤ (atol:ℝ)+(rtol:ℝ)*|deriv (denote o) a| := by
  unfold checkGradient at h
  split at h
  next a v d ha hv hd =>
    split at h
    next _ =>
      split at h
      next b hb =>
        obtain ⟨hg,he⟩ := reference_sound o a n b hb
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
        refine ⟨a,v,d,ha,hv,hd,hg,within_sound _ _ _ _ _ he.1 h1,?_⟩
        rw [(unary_jet o a hg).first_deriv.deriv]
        exact within_sound _ _ _ _ _ he.2.1 h2
      next _ => contradiction
    next _ => contradiction
  next _ => contradiction

end AxiomADResearch.NativeUnaryAdmission
