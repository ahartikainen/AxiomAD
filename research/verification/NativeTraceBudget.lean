import NativeArithmeticTrace

namespace AxiomADResearch.NativeTraceBudget
open Aeneas Aeneas.Std Result native_guards NativeSignedError NativeArithmeticTrace

local instance : Inhabited ArithmeticTraceRow := ⟨⟨0#u8,0#usize,0#usize,0#usize⟩⟩

/-- Independent exact-real primitive semantics. Division and square root have
    separate domain obligations; Lean's totalized division is not an excuse
    to admit a singular input. -/
noncomputable def realOp (op : Nat) (a b c : ℝ) : ℝ :=
  match op with
  | 0 => -a
  | 1 => a*a
  | 2 => 1/a
  | 3 => a+b
  | 4 => a-b
  | 5 => a*b
  | 6 => a/b
  | 7 => Real.sqrt a
  | 8 => a*b+c
  | _ => 0

def realDomain (op : Nat) (a b : ℝ) : Prop :=
  (op = 2 → a ≠ 0) ∧ (op = 6 → b ≠ 0) ∧ (op = 7 → 0 < a)

def margin (op : Nat) (a b ea eb : ℝ) : Prop :=
  (op = 2 → ea < |a|) ∧ (op = 6 → eb < |b|) ∧ (op = 7 → ea < a)

noncomputable def mulBudget (a b ea eb : ℝ) : ℝ := |a| * eb+ea*(|b| + eb)
noncomputable def divBudget (a b ea eb : ℝ) : ℝ :=
  ea/|b| + (|a| + ea)*(eb/(|b| * (|b| - eb)))

/-- A posteriori radius from the rounded operands and their radii alone.
    The root bound is deliberately conservative; it uses rational arithmetic
    for dyadic operands/radii and avoids a second square-root approximation. -/
noncomputable def perturbBudget (op : Nat) (a b ea eb ec : ℝ) : ℝ :=
  match op with
  | 0 => ea
  | 1 => mulBudget a a ea ea
  | 2 => divBudget 1 a 0 ea
  | 3 => ea+eb
  | 4 => ea+eb
  | 5 => mulBudget a b ea eb
  | 6 => divBudget a b ea eb
  | 7 => ea / min 1 a
  | 8 => mulBudget a b ea eb+ec
  | _ => 0

private theorem magnitude_bound (a x e : ℝ) (h : |a-x| ≤ e) : |x| ≤ |a| + e := by
  calc
    |x| = |a+(x-a)| := by congr 1; ring
    _ ≤ |a| + |x-a| := abs_add_le _ _
    _ ≤ _ := by rw [abs_sub_comm x a]; exact add_le_add le_rfl h

private theorem mul_perturb (a b x y ea eb : ℝ) (ha : |a-x| ≤ ea) (hb : |b-y| ≤ eb) :
    |a*b-x*y| ≤ mulBudget a b ea eb := by
  unfold mulBudget
  rw [show a*b-x*y = a*(b-y)+(a-x)*y by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (magnitude_bound b y eb hb) ((abs_nonneg _).trans ha))

private theorem denom_margin (b y eb : ℝ) (hb : |b-y| ≤ eb) (hm : eb < |b|) :
    0 < |b| - eb ∧ |b| - eb ≤ |y| := by
  have ht : |b| ≤ |y| + eb := magnitude_bound y b eb (by rwa [abs_sub_comm])
  exact ⟨by linarith,by linarith⟩

private theorem inv_perturb (b y eb : ℝ) (hb : |b-y| ≤ eb) (hm : eb < |b|) :
    |b⁻¹-y⁻¹| ≤ eb/(|b| * (|b| - eb)) := by
  obtain ⟨hp,hl⟩ := denom_margin b y eb hb hm
  have he : 0 ≤ eb := (abs_nonneg _).trans hb
  have hbn : b ≠ 0 := abs_pos.mp (he.trans_lt hm)
  have hyn : y ≠ 0 := abs_pos.mp (hp.trans_le hl)
  rw [show b⁻¹-y⁻¹ = (y-b)/(b*y) by field_simp [hbn,hyn],abs_div,abs_mul,abs_sub_comm y b]
  exact (div_le_div_of_nonneg_right hb (by positivity)).trans
    (div_le_div_of_nonneg_left he (by positivity) (mul_le_mul_of_nonneg_left hl (abs_nonneg _)))

private theorem div_perturb (a b x y ea eb : ℝ) (ha : |a-x| ≤ ea) (hb : |b-y| ≤ eb)
    (hm : eb < |b|) : |a/b-x/y| ≤ divBudget a b ea eb := by
  unfold divBudget
  rw [show a/b-x/y=(a-x)/b+x*(b⁻¹-y⁻¹) by simp only [div_eq_mul_inv]; ring]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_mul]
  apply add_le_add (div_le_div_of_nonneg_right ha (abs_nonneg _))
  exact mul_le_mul (magnitude_bound a x ea ha) (inv_perturb b y eb hb hm) (abs_nonneg _)
    (by have := (abs_nonneg _).trans ha; positivity)

private theorem sqrt_perturb (a x ea : ℝ) (ha : |a-x| ≤ ea) (hm : ea < a) :
    |Real.sqrt a-Real.sqrt x| ≤ ea/min 1 a := by
  have he : 0 ≤ ea := (abs_nonneg _).trans ha
  have hap : 0 < a := he.trans_lt hm
  have hxp : 0 < x := by have := (abs_le.mp ha).2; linarith
  have hs : 0 < min 1 a := lt_min (by norm_num) hap
  have hsa := Real.sq_sqrt hap.le
  have hsx := Real.sq_sqrt hxp.le
  have hpa := Real.sqrt_nonneg a
  have hpx := Real.sqrt_nonneg x
  have hmin : min 1 a ≤ Real.sqrt a := by
    by_cases h : a ≤ 1
    · rw [min_eq_right h]
      nlinarith [sq_nonneg (Real.sqrt a-1)]
    · rw [min_eq_left (le_of_not_ge h)]
      by_contra hn
      have hh : Real.sqrt a < 1 := lt_of_not_ge hn
      nlinarith [sq_nonneg (Real.sqrt a-1)]
  have hd : 0 < Real.sqrt a + Real.sqrt x := by positivity
  have hid : Real.sqrt a - Real.sqrt x = (a-x)/(Real.sqrt a+Real.sqrt x) := by
    apply (eq_div_iff (ne_of_gt hd)).2
    nlinarith
  rw [hid,abs_div,abs_of_pos hd]
  exact (div_le_div_of_nonneg_right ha hd.le).trans
    (div_le_div_of_nonneg_left he hs (by linarith))

/-- Every arithmetic group has a signed perturbation rule. The margin checks
    prove the exact denominator/root domain rather than presupposing it. -/
theorem primitive_perturb (op : Nat) (a b c x y z ea eb ec : ℝ)
    (ha : |a-x| ≤ ea) (hb : |b-y| ≤ eb) (hc : |c-z| ≤ ec)
    (hm : margin op a b ea eb) (hop : op ≤ 8) :
    realDomain op x y ∧ |realOp op a b c-realOp op x y z| ≤ perturbBudget op a b ea eb ec := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro h
    have hh := denom_margin a x ea ha (hm.1 h)
    exact abs_pos.mp (hh.1.trans_le hh.2)
  · intro h
    have hh := denom_margin b y eb hb (hm.2.1 h)
    exact abs_pos.mp (hh.1.trans_le hh.2)
  · intro h
    have hh := (abs_le.mp ha).2
    have hh' := hm.2.2 h
    linarith
  · have hopcases : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 8 := by omega
    rcases hopcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [realOp,perturbBudget]
      rw [show -a- -x = -(a-x) by ring,abs_neg]
      exact ha
    · exact mul_perturb a a x x ea ea ha ha
    · exact div_perturb 1 a 1 x 0 ea (by simp) ha (hm.1 rfl)
    · simp only [realOp,perturbBudget]
      rw [show a+b-(x+y) = (a-x)+(b-y) by ring]
      exact (abs_add_le _ _).trans (add_le_add ha hb)
    · simp only [realOp,perturbBudget]
      rw [show a-b-(x-y) = (a-x)-(b-y) by ring]
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add ha hb)
    · exact mul_perturb a b x y ea eb ha hb
    · exact div_perturb a b x y ea eb ha hb (hm.2.1 rfl)
    · exact sqrt_perturb a x ea ha (hm.2.2 rfl)
    · simp only [realOp,perturbBudget]
      rw [show a*b+c-(x*y+z) = (a*b-x*y)+(c-z) by ring]
      exact (abs_add_le _ _).trans (add_le_add (mul_perturb a b x y ea eb ha hb) hc)

private theorem exactReal_eq (op a b c : Nat) :
    exactReal op a b c = realOp op (wordReal a) (wordReal b) (wordReal c) := by rfl

/-- Local arithmetic certificate plus the three incoming error radii gives
    an exact-real output radius, with no global rounding oracle. -/
theorem word_step_budget (op : Nat) (a b c out : U64) (x y z ea eb ec : ℝ)
    (h : NativeBinary64Dispatch.wordCertificate op a.val b.val c.val out.val)
    (ha : |wordReal a.val-x| ≤ ea) (hb : |wordReal b.val-y| ≤ eb) (hc : |wordReal c.val-z| ≤ ec)
    (hm : margin op (wordReal a.val) (wordReal b.val) ea eb) :
    realDomain op x y ∧
    |wordReal out.val-realOp op x y z| ≤ roundBudget out.val +
      perturbBudget op (wordReal a.val) (wordReal b.val) ea eb ec := by
  have hop : op ≤ 8 := by obtain ⟨_,_,_,_,h⟩ := h; cases h <;> decide
  obtain ⟨hd,hbnd⟩ := primitive_perturb op _ _ _ x y z ea eb ec ha hb hc hm hop
  refine ⟨hd,?_⟩
  have hl := word_certificate_error op a b c out h
  rw [exactReal_eq] at hl
  exact (abs_sub_le (wordReal out.val) (realOp op (wordReal a.val) (wordReal b.val) (wordReal c.val))
    (realOp op x y z)).trans (add_le_add hl hbnd)

/-- The ordered real target of the admitted trace. Inputs are the exact
    decoded supplied words; intermediate targets never use rounded results.
    No derivative semantics are attached to this raw primitive trace yet. -/
noncomputable def traceExact (words : Words) (rows : Rows) (i : Nat) : ℝ :=
  if i < words.length-rows.length then wordReal words.val[i]!.val
  else
    if _h : (rows.val[i-(words.length-rows.length)]!).a.val < i ∧ (rows.val[i-(words.length-rows.length)]!).b.val < i ∧ (rows.val[i-(words.length-rows.length)]!).c.val < i then
      realOp (rows.val[i-(words.length-rows.length)]!).op.val (traceExact words rows (rows.val[i-(words.length-rows.length)]!).a.val) (traceExact words rows (rows.val[i-(words.length-rows.length)]!).b.val) (traceExact words rows (rows.val[i-(words.length-rows.length)]!).c.val)
    else 0
termination_by i
decreasing_by all_goals (dsimp at *; omega)

private theorem exact_input (words : Words) (rows : Rows) (i : Nat)
    (hi : i < words.length-rows.length) :
    traceExact words rows i = wordReal words.val[i]!.val := by
  rw [traceExact,ite_eq_left hi]

private theorem exact_row (words : Words) (rows : Rows) (k : Nat)
    (h : rowAdmitted words (words.length-rows.length+k) rows.val[k]!) :
    traceExact words rows (words.length-rows.length+k) =
      realOp rows.val[k]!.op.val
        (traceExact words rows rows.val[k]!.a.val)
        (traceExact words rows rows.val[k]!.b.val)
        (traceExact words rows rows.val[k]!.c.val) := by
  rw [traceExact,ite_eq_right (by omega : ¬ words.length-rows.length+k < words.length-rows.length)]
  simp only [Nat.add_sub_cancel_left]
  rw [dite_eq_left ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩]

/-- Radius recurrence over the reported words. Domain margins are required
    on the incoming radii. All terms depend only on the rounded trace and
    previous radii. Exact targets are not an input to this certificate. -/
def traceRadiusSpec (words : Words) (rows : Rows) (radius : Nat → ℝ) : Prop :=
  let inputs := words.length-rows.length
  (∀ i < inputs, radius i = 0) ∧
  ∀ k < rows.length,
    let r := rows.val[k]!
    let a := wordReal words.val[r.a.val]!.val
    let b := wordReal words.val[r.b.val]!.val
    margin r.op.val a b (radius r.a.val) (radius r.b.val) ∧
    radius (inputs+k) = roundBudget words.val[inputs+k]!.val +
      perturbBudget r.op.val a b (radius r.a.val) (radius r.b.val) (radius r.c.val)

/-- Global propagation through an arbitrary admitted raw SSA arithmetic
    trace. The radius recurrence requires only reported words and checked
    margins. This is not yet a theorem that the V4 AD executor emits such
    a trace, or an executable radius checker. -/
theorem admitted_trace_budget (words : Words) (rows : Rows) (radius : Nat → ℝ)
    (ha : traceAdmitted words rows) (hb : traceRadiusSpec words rows radius) :
    ∀ i < words.length, |wordReal words.val[i]!.val-traceExact words rows i| ≤ radius i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases hinput : i < words.length-rows.length
    · rw [exact_input words rows i hinput,hb.1 i hinput,sub_self,abs_zero]
    · have hge : words.length-rows.length ≤ i := by omega
      let k := i-(words.length-rows.length)
      have he : i = words.length-rows.length+k := by omega
      have hk : k < rows.length := by omega
      have hrow := ha.2.2.2 k hk
      have hbound := hb.2 k hk
      rw [← he] at hrow hbound
      obtain ⟨_,hpa,hpb,hpc,hcert⟩ := hrow
      obtain ⟨hm,hr⟩ := hbound
      obtain ⟨_,hstep⟩ := word_step_budget _ _ _ _ _ _ _ _ _ _ _ hcert
        (ih _ hpa (by omega)) (ih _ hpb (by omega)) (ih _ hpc (by omega)) hm
      rw [he,exact_row words rows k (ha.2.2.2 k hk),←he,hr]
      exact hstep

/-- Certified margins also prove the domain of every exact real operation,
    not just of the rounded arithmetic used to produce the trace. -/
theorem admitted_trace_domains (words : Words) (rows : Rows) (radius : Nat → ℝ)
    (ha : traceAdmitted words rows) (hb : traceRadiusSpec words rows radius) :
    ∀ k < rows.length, realDomain rows.val[k]!.op.val
      (traceExact words rows rows.val[k]!.a.val) (traceExact words rows rows.val[k]!.b.val) := by
  intro k hk
  obtain ⟨ho,hpa,hpb,hpc,hcert⟩ := ha.2.2.2 k hk
  have hbudget := admitted_trace_budget words rows radius ha hb
  exact (word_step_budget _ _ _ _ _ _ _ _ _ _ _ hcert
    (hbudget _ (by omega)) (hbudget _ (by omega)) (hbudget _ (by omega)) (hb.2 k hk).1).1

/-- End-to-end result for the actual extracted raw-word trace admission API.
    The additional radius recurrence is a separate mathematical contract. -/
theorem verify_arithmetic_trace_budget (words : Words) (rows : Rows) (radius : Nat → ℝ)
    (hb : traceRadiusSpec words rows radius) :
    verify_arithmetic_trace words rows ⦃ r => r = true →
      (∀ i < words.length, |wordReal words.val[i]!.val-traceExact words rows i| ≤ radius i) ∧
      (∀ k < rows.length, realDomain rows.val[k]!.op.val
        (traceExact words rows rows.val[k]!.a.val) (traceExact words rows rows.val[k]!.b.val)) ⦄ := by
  apply WP.spec_mono (verify_arithmetic_trace_spec words rows)
  intro r hr ht
  exact ⟨admitted_trace_budget words rows radius (hr ht) hb,admitted_trace_domains words rows radius (hr ht) hb⟩

end AxiomADResearch.NativeTraceBudget
