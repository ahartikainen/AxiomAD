import NativeTraceBudget

namespace AxiomADResearch.NativeExecutableBudget
open Aeneas Aeneas.Std Result native_guards NativeSignedError NativeArithmeticTrace
  NativeTraceBudget NativeBinary64OperationRounding NativeBinary64Rounding

local instance : Inhabited ArithmeticTraceRow := ⟨⟨0#u8,0#usize,0#usize,0#usize⟩⟩

/-- Executable exact-rational counterpart of the signed binary64 decoder.
    The raw arithmetic admission contract separately excludes nonfinite words. -/
def wordRat (w : Nat) : ℚ := (wordScaled w : ℚ) / (2:ℚ)^1074

def roundRat (w : Nat) : ℚ := (2:ℚ)^indexPower (magnitudeIndex w) / 2 / (2:ℚ)^1074

theorem wordRat_cast (w : Nat) : (wordRat w : ℝ) = wordReal w := by
  unfold wordRat wordReal
  rw [scaledReal_int,unitScale_eq]
  push_cast
  rfl

theorem roundRat_cast (w : Nat) : (roundRat w : ℝ) = roundBudget w := by
  unfold roundRat roundBudget
  rw [unitScale_eq]
  push_cast
  rfl

def mulRat (a b ea eb : ℚ) : ℚ := |a| * eb + ea * (|b| + eb)
def divRat (a b ea eb : ℚ) : ℚ := ea / |b| + (|a| + ea) * (eb / (|b| * (|b| - eb)))

theorem mulRat_cast (a b ea eb : ℚ) : (mulRat a b ea eb : ℝ) = mulBudget a b ea eb := by
  unfold mulRat mulBudget
  push_cast
  rfl

theorem divRat_cast (a b ea eb : ℚ) : (divRat a b ea eb : ℝ) = divBudget a b ea eb := by
  unfold divRat divBudget
  push_cast
  rfl

def perturbRat (op : Nat) (a b ea eb ec : ℚ) : ℚ :=
  match op with
  | 0 => ea
  | 1 => mulRat a a ea ea
  | 2 => divRat 1 a 0 ea
  | 3 => ea+eb
  | 4 => ea+eb
  | 5 => mulRat a b ea eb
  | 6 => divRat a b ea eb
  | 7 => ea / min 1 a
  | 8 => mulRat a b ea eb+ec
  | _ => 0

theorem perturbRat_cast (op : Nat) (a b ea eb ec : ℚ) :
    (perturbRat op a b ea eb ec : ℝ) = perturbBudget op a b ea eb ec := by
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _+9 =>
    simp [perturbRat,perturbBudget,mulRat_cast,divRat_cast, Rat.cast_min]

def marginRat (op : Nat) (a b ea eb : ℚ) : Bool :=
  decide ((op = 2 → ea < |a|) ∧ (op = 6 → eb < |b|) ∧ (op = 7 → ea < a))

theorem marginRat_spec (op : Nat) (a b ea eb : ℚ) :
    marginRat op a b ea eb = true ↔ margin op a b ea eb := by
  simp [marginRat,margin,← Rat.cast_abs]
  tauto

/-- All operands, including padding operands, are checked before reading the
    radii. Invalid shapes/indices cannot be hidden behind a zero radius. -/
def rowRadius (words : Words) (r : ArithmeticTraceRow) (out : Nat) (rs : Array ℚ) : Option ℚ :=
  if r.op.val ≤ 8 ∧ out < words.length ∧ r.a.val < out ∧ r.b.val < out ∧ r.c.val < out ∧
      r.a.val < rs.size ∧ r.b.val < rs.size ∧ r.c.val < rs.size then
    let ea := rs[r.a.val]!
    let eb := rs[r.b.val]!
    let ec := rs[r.c.val]!
    let a := wordRat words.val[r.a.val]!.val
    let b := wordRat words.val[r.b.val]!.val
    if marginRat r.op.val a b ea eb then
      some (roundRat words.val[out]!.val + perturbRat r.op.val a b ea eb ec)
    else none
  else none

/-- Check the whole supplied radius table using exact rational equality.
    Independent of the candidate producer, with no floating-point tolerance.
    The raw word/rounding admission is checked separately. -/
def checkRadii (words : Words) (rows : Rows) (rs : Array ℚ) : Bool :=
  let inputs := words.length - rows.length
  rows.length < words.length && words.length ≤ 1000000 && rs.size == words.length &&
    (List.range inputs).all (fun i => rs[i]! == 0) &&
    (List.range rows.length).all (fun k =>
      rowRadius words rows.val[k]! (inputs+k) rs == some rs[inputs+k]!)

/-- Fast producer followed by the independent checker. The producer's
    implementation need not be trusted for soundness of successful results. -/
def proposeRadii (words : Words) (rows : Rows) : Option (Array ℚ) := do
  if rows.length ≥ words.length || words.length > 1000000 then none else
  let inputs := words.length-rows.length
  let mut rs := Array.replicate inputs (0:ℚ)
  for k in [:rows.length] do
    let e ← rowRadius words rows.val[k]! (inputs+k) rs
    rs := rs.push e
  pure rs

def computeRadii (words : Words) (rows : Rows) : Option (Array ℚ) :=
  match proposeRadii words rows with
  | none => none
  | some rs => if checkRadii words rows rs then some rs else none

/-- A successful row lookup uses exactly the corresponding radius registers. -/
theorem rowRadius_sound (words : Words) (r : ArithmeticTraceRow) (out : Nat)
    (rs : Array ℚ) (e : ℚ) (hlen : rs.size = words.length)
    (ha : rowAdmitted words out r) (hr : rowRadius words r out rs = some e) :
    margin r.op.val (wordReal words.val[r.a.val]!.val) (wordReal words.val[r.b.val]!.val)
      (rs[r.a.val]! : ℝ) (rs[r.b.val]! : ℝ) ∧
    (e : ℝ) = roundBudget words.val[out]!.val + perturbBudget r.op.val
      (wordReal words.val[r.a.val]!.val) (wordReal words.val[r.b.val]!.val)
      (rs[r.a.val]! : ℝ) (rs[r.b.val]! : ℝ) (rs[r.c.val]! : ℝ) := by
  obtain ⟨ho,hpa,hpb,hpc,hcert⟩ := ha
  have hop : r.op.val ≤ 8 := by
    generalize htag : r.op.val = op at hcert ⊢
    obtain ⟨_,_,_,_,h⟩ := hcert
    cases h <;> decide
  have hia : r.a.val < rs.size := by omega
  have hib : r.b.val < rs.size := by omega
  have hic : r.c.val < rs.size := by omega
  unfold rowRadius at hr
  rw [ite_eq_left ⟨hop,ho,hpa,hpb,hpc,hia,hib,hic⟩] at hr
  dsimp only at hr
  split at hr
  next hm =>
    have hm' := (marginRat_spec _ _ _ _ _).mp hm
    rw [wordRat_cast,wordRat_cast] at hm'
    refine ⟨hm',?_⟩
    injection hr with hval
    rw [← hval]
    push_cast
    rw [roundRat_cast,perturbRat_cast,wordRat_cast,wordRat_cast]
  next _ => simp at hr

/-- The executable exact-rational checker discharges the entire radius
    recurrence; no assumed floating-point computation of the radii remains. -/
theorem checkRadii_spec (words : Words) (rows : Rows) (rs : Array ℚ)
    (ha : traceAdmitted words rows) (hc : checkRadii words rows rs = true) :
    traceRadiusSpec words rows (fun i => (rs[i]! : ℝ)) := by
  simp only [checkRadii, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨_,_⟩,hlen⟩,hin⟩,hrows⟩ := hc
  refine ⟨?_,?_⟩
  · intro i hi
    change (rs[i]! : ℝ) = 0
    rw [hin i hi]
    norm_num
  · intro k hk
    exact rowRadius_sound words rows.val[k]! (words.length-rows.length+k) rs _ hlen
      (ha.2.2.2 k hk) (hrows k hk)

theorem computeRadii_checked (words : Words) (rows : Rows) (rs : Array ℚ)
    (h : computeRadii words rows = some rs) : checkRadii words rows rs = true := by
  unfold computeRadii at h
  cases hp : proposeRadii words rows with
  | none => simp [hp] at h
  | some cand =>
    simp only [hp] at h
    split at h
    next ht => have he : cand = rs := Option.some.inj h; simpa [he] using ht
    next _ => simp at h

theorem computed_trace_budget (words : Words) (rows : Rows) (rs : Array ℚ)
    (ha : traceAdmitted words rows) (h : computeRadii words rows = some rs) :
    (∀ i < words.length, |wordReal words.val[i]!.val-traceExact words rows i| ≤ (rs[i]! : ℝ)) ∧
    (∀ k < rows.length, realDomain rows.val[k]!.op.val
      (traceExact words rows rows.val[k]!.a.val) (traceExact words rows rows.val[k]!.b.val)) := by
  have hb := checkRadii_spec words rows rs ha (computeRadii_checked words rows rs h)
  exact ⟨admitted_trace_budget words rows _ ha hb,admitted_trace_domains words rows _ ha hb⟩

end AxiomADResearch.NativeExecutableBudget
