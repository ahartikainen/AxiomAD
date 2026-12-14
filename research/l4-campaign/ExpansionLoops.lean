import Lean

/-! Independent loop contracts for staged count conversion, seed initialization,
    and ordered reduction layouts. These are not extracted-Rust theorems. -/
namespace AxiomAD.L4Campaign.ExpansionLoops
set_option autoImplicit false

section Count
-- Model the repeated unsigned division by two in count_word.
def halve (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => halve n k / 2

theorem halve_invariant (n k : Nat) : halve n k = n / 2^k := by
  induction k with
  | zero => simp [halve]
  | succ k ih => rw [halve, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]

theorem halve_stop (n k : Nat) (hn : 0 < n) (h : halve n k = 1) : n.log2 = k := by
  rw [halve_invariant] at h
  apply (Nat.log2_eq_iff (Nat.ne_of_gt hn)).2
  constructor
  · have hh := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).1 (show 1 ≤ n / 2^k by omega)
    simpa using hh
  · have hh := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).1 (show n / 2^k < 2 by omega)
    rw [Nat.pow_succ, Nat.mul_comm]
    exact hh

theorem count_exponent_bound (n : Nat) (hn : 0 < n) (hmax : n ≤ 1048576) : n.log2 ≤ 20 := by
  have h := (Nat.log2_lt (Nat.ne_of_gt hn) (k := 21)).2 (show n < 2^21 by omega)
  omega

theorem count_loop_terminates (n : Nat) (hn : 0 < n) :
    halve n n.log2 = 1 ∧ ∀ k, k < n.log2 → 1 < halve n k := by
  have hl := Nat.log2_self_le (Nat.ne_of_gt hn)
  have hu := Nat.lt_log2_self (n := n)
  constructor
  · rw [halve_invariant]
    have hlo := (Nat.le_div_iff_mul_le (Nat.two_pow_pos n.log2)).2 (show 1 * 2^n.log2 ≤ n by simpa using hl)
    have hhi := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n.log2)).2 (show n < 2 * 2^n.log2 by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hu)
    omega
  · intro k hk
    rw [halve_invariant]
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (show k+1 ≤ n.log2 by omega)
    have h := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).2 (show 2 * 2^k ≤ n by rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.le_trans hpow hl)
    omega

def scaled (n e : Nat) : Nat := n * 2^(52-e)
def fraction (n e : Nat) : Nat := (n <<< (52-e)) &&& (2^52-1)
def countBits (n e : Nat) : Nat := ((1023+e) <<< 52) ||| fraction n e

theorem scaled_normalized (n e : Nat) (he : e ≤ 52) (lo : 2^e ≤ n) (hi : n < 2^(e+1)) :
    2^52 ≤ scaled n e ∧ scaled n e < 2^53 := by
  have hp : 2^e * 2^(52-e) = 2^52 := by rw [← Nat.pow_add, show e+(52-e)=52 by omega]
  have hq : 2^(e+1) * 2^(52-e) = 2^53 := by rw [← Nat.pow_add, show e+1+(52-e)=53 by omega]
  unfold scaled
  exact ⟨hp ▸ Nat.mul_le_mul_right _ lo, hq ▸ Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos _)⟩

theorem scaled_exact (n e : Nat) (he : e ≤ 52) : scaled n e * 2^e = n * 2^52 := by
  unfold scaled
  rw [Nat.mul_assoc, ← Nat.pow_add, show 52-e+e=52 by omega]

theorem fraction_exact (n e : Nat) (lo : 2^52 ≤ scaled n e) (hi : scaled n e < 2^53) :
    fraction n e = scaled n e - 2^52 := by
  unfold fraction
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  change scaled n e % 2^52 = _
  have hdivlo := (Nat.le_div_iff_mul_le (Nat.two_pow_pos 52)).2 (show 1 * 2^52 ≤ scaled n e by simpa using lo)
  have hdivhi := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 52)).2 (show scaled n e < 2 * 2^52 by exact hi)
  have hdiv : scaled n e / 2^52 = 1 := by omega
  have h := Nat.mod_add_div (scaled n e) (2^52)
  rw [hdiv, Nat.mul_one] at h
  omega

theorem count_word_fields (n e : Nat) :
    countBits n e / 2^52 = 1023+e ∧ countBits n e % 2^52 = fraction n e := by
  have hf : fraction n e < 2^52 := by
    unfold fraction
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold countBits
  rw [← Nat.shiftLeft_add_eq_or_of_lt hf, Nat.shiftLeft_eq, Nat.mul_comm (1023+e)]
  constructor
  · rw [Nat.mul_add_div (Nat.two_pow_pos 52), Nat.div_eq_of_lt hf, Nat.add_zero]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf]

-- Finite, positive normal binary64 with exact decoded integer value.
-- The scaled equality states (2^52 + fraction) * 2^e / 2^52 = n
-- without depending on a floating-point evaluator or rounded division.
theorem count_word_exact (n : Nat) (hn : 0 < n) (hmax : n ≤ 1048576) :
    let e := n.log2
    let w := countBits n e
    e ≤ 20 ∧ w < 2^63 ∧ w / 2^52 = 1023+e ∧
      (2^52 + w % 2^52) * 2^e = n * 2^52 := by
  dsimp only
  have he := count_exponent_bound n hn hmax
  have hnorm := scaled_normalized n n.log2 (by omega) (Nat.log2_self_le (Nat.ne_of_gt hn)) (Nat.lt_log2_self (n := n))
  have hf := fraction_exact n n.log2 hnorm.1 hnorm.2
  have hw := count_word_fields n n.log2
  refine ⟨he, ?_, hw.1, ?_⟩
  · change countBits n n.log2 < 2048 * 2^52
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 52)).1
    rw [hw.1]
    omega
  · rw [hw.2, hf, Nat.add_comm, Nat.sub_add_cancel hnorm.1, scaled_exact n n.log2 (by omega)]
end Count

section Seeds
-- Words are Naturals here; the native word domain is separately bounded to u64.
abbrev WordPair := Nat × Nat

def finite (w : Nat) : Bool := w / 2^52 % 2048 != 2047
def validPair (x : WordPair) : Bool := finite x.1 && finite x.2
def maskPair (x : WordPair) (a : Bool) : WordPair := (x.1, if a then x.2 else 0)

def maskInputs : List WordPair → List Bool → Option (List WordPair)
  | [], [] => some []
  | x::xs, a::as => if validPair x then (maskInputs xs as).map (fun tail => maskPair x a :: tail) else none
  | _, _ => none

theorem mask_inputs_policy (xs : List WordPair) (as : List Bool) :
    maskInputs xs as = if xs.length = as.length ∧ xs.all validPair = true
      then some (List.zipWith maskPair xs as) else none := by
  induction xs generalizing as with
  | nil => cases as <;> simp [maskInputs]
  | cons x xs ih =>
    cases as with
    | nil => simp [maskInputs]
    | cons a as =>
      simp only [maskInputs, ih, List.length_cons, Nat.add_right_cancel_iff,
        List.all_cons, Bool.and_eq_true, List.zipWith_cons_cons]
      cases validPair x <;> simp
      by_cases hlen : xs.length = as.length <;> by_cases hall : xs.all validPair = true <;> simp [hlen,hall]

theorem mask_inputs_rejection (xs : List WordPair) (as : List Bool) :
    maskInputs xs as = none ↔ xs.length ≠ as.length ∨ xs.all validPair ≠ true := by
  rw [mask_inputs_policy]
  by_cases hlen : xs.length = as.length <;> by_cases hall : xs.all validPair = true <;> simp [hlen,hall]

theorem mask_inputs_length (xs ys : List WordPair) (as : List Bool) (h : maskInputs xs as = some ys) :
    ys.length = xs.length ∧ ys.length = as.length := by
  rw [mask_inputs_policy] at h
  split at h
  next hp =>
    have he := Option.some.inj h
    subst ys
    simp [List.length_zipWith, hp.1]
  next => contradiction

theorem mask_inputs_pointwise (xs ys : List WordPair) (as : List Bool) (i : Nat)
    (x : WordPair) (a : Bool) (h : maskInputs xs as = some ys)
    (hx : xs[i]? = some x) (ha : as[i]? = some a) : ys[i]? = some (maskPair x a) := by
  rw [mask_inputs_policy] at h
  split at h
  next =>
    have he := Option.some.inj h
    subst ys
    rw [List.getElem?_zipWith, hx, ha]
  next => contradiction

-- Export masking affects only the input prefix, never intermediate slots.
def exportMask (zero : WordPair) : List Bool → List WordPair → List WordPair
  | [], ys => ys
  | _::_, [] => []
  | a::as, y::ys => (if a then y else zero) :: exportMask zero as ys

theorem export_mask_length (zero : WordPair) (as : List Bool) (ys : List WordPair) :
    (exportMask zero as ys).length = ys.length := by
  induction as generalizing ys with
  | nil => rfl
  | cons a as ih => cases ys <;> simp [exportMask, ih]

theorem export_mask_suffix (zero : WordPair) (as : List Bool) (ys : List WordPair) :
    (exportMask zero as ys).drop as.length = ys.drop as.length := by
  induction as generalizing ys with
  | nil => rfl
  | cons a as ih => cases ys <;> simp [exportMask, ih]

theorem export_mask_pointwise (zero : WordPair) (as : List Bool) (ys : List WordPair)
    (i : Nat) (a : Bool) (y : WordPair) (ha : as[i]? = some a) (hy : ys[i]? = some y) :
    (exportMask zero as ys)[i]? = some (if a then y else zero) := by
  induction as generalizing ys i with
  | nil => simp at ha
  | cons b bs ih =>
    cases ys with
    | nil => simp at hy
    | cons z zs =>
      cases i with
      | zero => simp at ha hy; simp [exportMask,ha,hy]
      | succ i => simp [exportMask]; exact ih zs i (by simpa using ha) (by simpa using hy)
end Seeds

section Reduction
-- Exact position formulas for the left-to-right prefix and sample SD loops.
def prefixAcc (inputs i : Nat) : Nat := if i = 0 then 0 else inputs+i-1

theorem prefix_step_prior (inputs n i : Nat) (hn : 0 < n) (hi : 0 < i) (hni : i < n) (hin : n ≤ inputs) :
    prefixAcc inputs (i-1) < inputs+i-1 ∧ i < inputs+i-1 ∧ prefixAcc inputs i = inputs+i-1 := by
  unfold prefixAcc
  simp [Nat.ne_of_gt hi]
  split <;> omega

theorem prefix_final (inputs n : Nat) (hn : 0 < n) (hin : n ≤ inputs) :
    prefixAcc inputs (n-1) < inputs+n-1 := by
  unfold prefixAcc
  split <;> omega

def meanAt (n : Nat) : Nat := 2*n
def sdBase (n : Nat) : Nat := 2*n+2
def centerAt (n i : Nat) : Nat := sdBase n + (if i=0 then 0 else 3*i-1)
def squareAt (n i : Nat) : Nat := centerAt n i + 1
def ssAt (n i : Nat) : Nat := sdBase n + 3*i+1
def varianceAt (n : Nat) : Nat := sdBase n + 3*n-1
def sdAt (n : Nat) : Nat := varianceAt n + 1

theorem mean_layout (n : Nat) (hn : 0 < n) :
    prefixAcc (n+1) (n-1) < meanAt n ∧ n < meanAt n ∧ meanAt n+1 = (n+1)+n := by
  have h := prefix_final (n+1) n hn (by omega)
  unfold meanAt
  omega

theorem sd_mean_layout (n : Nat) (hn : 2 ≤ n) :
    prefixAcc (n+2) (n-1) < sdBase n-1 ∧ n < sdBase n-1 := by
  have h := prefix_final (n+2) n (by omega) (by omega)
  unfold sdBase
  omega

theorem sd_center_operands (n i : Nat) (hn : 2 ≤ n) (hi : i < n) :
    i < centerAt n i ∧ sdBase n-1 < centerAt n i := by
  unfold centerAt sdBase
  split <;> omega

theorem sd_first_square (n : Nat) : squareAt n 0 = ssAt n 0 := by
  simp [squareAt, centerAt, ssAt]

theorem sd_later_accumulation (n i : Nat) (hi : 0 < i) :
    ssAt n (i-1)+1 = centerAt n i ∧ centerAt n i < squareAt n i ∧
    squareAt n i+1 = ssAt n i := by
  simp [ssAt, squareAt, centerAt, Nat.ne_of_gt hi]
  omega

theorem sd_variance_operands (n : Nat) (hn : 2 ≤ n) :
    ssAt n (n-1)+1 = varianceAt n ∧ n+1 < varianceAt n := by
  unfold ssAt varianceAt sdBase
  omega

theorem sd_exact_tape_size (n : Nat) (hn : 2 ≤ n) :
    sdAt n+1 = (n+2)+(4*n+1) ∧ varianceAt n < sdAt n := by
  unfold sdAt varianceAt sdBase
  omega
-- A complete independent list model of the reduction emitter. Instruction
-- positions are absolute tape coordinates; each instruction adds one slot.
inductive Op where
  | add (a b : Nat) | mul (a b : Nat) | sub (a b : Nat) | div (a b : Nat)
  | square (a : Nat) | sqrt (a : Nat)

def prior (target : Nat) : Op → Prop
  | .add a b | .mul a b | .sub a b | .div a b => a < target ∧ b < target
  | .square a | .sqrt a => a < target

def chronological (target : Nat) : List Op → Prop
  | [] => True
  | op::ops => prior target op ∧ chronological (target+1) ops

theorem chronological_append (target : Nat) (xs ys : List Op) :
    chronological target (xs++ys) ↔
      chronological target xs ∧ chronological (target+xs.length) ys := by
  induction xs generalizing target with
  | nil => simp [chronological]
  | cons x xs ih =>
    simp only [List.cons_append, chronological, ih, List.length_cons]
    rw [show target+1+xs.length = target+(xs.length+1) by omega]
    exact and_assoc.symm

def prefixCode (inputs : Nat) (mul : Bool) : Nat → List Op
  | 0 => []
  | k+1 => prefixCode inputs mul k ++
      [if mul then .mul (prefixAcc inputs k) (k+1) else .add (prefixAcc inputs k) (k+1)]

theorem prefix_code_length (inputs : Nat) (mul : Bool) (k : Nat) :
    (prefixCode inputs mul k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixCode, ih]

theorem prefix_code_chronological (inputs : Nat) (mul : Bool) (k : Nat) (h : k < inputs) :
    chronological inputs (prefixCode inputs mul k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [prefixCode, chronological_append, prefix_code_length]
    refine ⟨ih (by omega), ?_⟩
    cases mul <;> simp [chronological, prior, prefixAcc] <;> split <;> omega

def sdSquares (n : Nat) : Nat → List Op
  | 0 => []
  | i+1 => sdSquares n i ++
      [.sub i (sdBase n-1), .square (centerAt n i)] ++
      (if i=0 then [] else [.add (ssAt n (i-1)) (squareAt n i)])

theorem sd_squares_length (n k : Nat) : (sdSquares n k).length = 3*k-1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sdSquares, List.length_append, List.length_append, ih]
    by_cases h : k=0 <;> simp [h] <;> omega

theorem sd_squares_next (n k : Nat) : sdBase n+(sdSquares n k).length = centerAt n k := by
  rw [sd_squares_length]
  unfold centerAt
  split <;> omega

theorem sd_squares_chronological (n k : Nat) (hn : 2 ≤ n) (hk : k ≤ n) :
    chronological (sdBase n) (sdSquares n k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [sdSquares, List.append_assoc, chronological_append, sd_squares_next]
    refine ⟨ih (by omega), ?_⟩
    have hc := sd_center_operands n k hn (by omega)
    simp only [List.cons_append, List.nil_append, chronological, prior]
    refine ⟨hc, Nat.lt_succ_self _, ?_⟩
    by_cases h : k=0
    · simp [h, chronological]
    · have hp := sd_later_accumulation n k (by omega)
      simp [h, chronological, prior, squareAt]
      omega

def meanCode (n : Nat) : List Op :=
  prefixCode (n+1) false (n-1) ++ [.div (prefixAcc (n+1) (n-1)) n]

def sampleSdCode (n : Nat) : List Op :=
  prefixCode (n+2) false (n-1) ++ [.div (prefixAcc (n+2) (n-1)) n] ++
    sdSquares n n ++ [.div (ssAt n (n-1)) (n+1), .sqrt (varianceAt n)]

theorem mean_code_contract (n : Nat) (hn : 0 < n) :
    (meanCode n).length = n ∧ chronological (n+1) (meanCode n) := by
  unfold meanCode
  constructor
  · simp [prefix_code_length]; omega
  · rw [chronological_append, prefix_code_length]
    refine ⟨prefix_code_chronological _ _ _ (by omega), ?_⟩
    have h := mean_layout n hn
    unfold meanAt at h
    simp [chronological, prior]
    omega

theorem sd_code_contract (n : Nat) (hn : 2 ≤ n) :
    (sampleSdCode n).length = 4*n+1 ∧ chronological (n+2) (sampleSdCode n) := by
  unfold sampleSdCode
  constructor
  · simp [prefix_code_length, sd_squares_length]; omega
  · rw [chronological_append, chronological_append, chronological_append]
    simp only [List.length_append, prefix_code_length, sd_squares_length, List.length_cons, List.length_nil]
    refine ⟨⟨⟨prefix_code_chronological _ _ _ (by omega), ?_⟩, ?_⟩, ?_⟩
    · have h := sd_mean_layout n hn
      unfold sdBase at h
      simp [chronological, prior]
      omega
    · rw [show n+2+(n-1+(0+1)) = sdBase n by unfold sdBase; omega]
      exact sd_squares_chronological n n hn (Nat.le_refl _)
    · have h := sd_variance_operands n hn
      unfold varianceAt sdBase at h ⊢
      simp [chronological, prior]
      omega
end Reduction
end AxiomAD.L4Campaign.ExpansionLoops
