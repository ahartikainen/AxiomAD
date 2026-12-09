import NativeExecutableBudget

namespace AxiomADResearch.NativeTraceBinding
open Aeneas Aeneas.Std Result ControlFlow native_guards NativeSignedError
  NativeArithmeticTrace NativeTraceBudget NativeExecutableBudget

abbrev Indices := Slice Usize

local instance : Inhabited ArithmeticTraceRow := ⟨⟨0#u8,0#usize,0#usize,0#usize⟩⟩

def prefixMatches (words expected : Words) : Prop :=
  expected.length ≤ words.length ∧ ∀ i < expected.length, words.val[i]! = expected.val[i]!

def outputsMatch (words : Words) (indices : Indices) (outputs : Words) : Prop :=
  indices.length = outputs.length ∧ ∀ i < indices.length,
    indices.val[i]!.val < words.length ∧ words.val[indices.val[i]!.val]! = outputs.val[i]!

private theorem prefix_loop_spec (words expected : Words) (i : Usize)
    (hlen : expected.length ≤ words.length) (hi : i.val ≤ expected.length)
    (hp : ∀ k < i.val, words.val[k]! = expected.val[k]!) :
    trace_prefix_matches_loop words expected i ⦃ r => r = true → prefixMatches words expected ⦄ := by
  unfold trace_prefix_matches_loop
  apply loop.spec_decr_nat (fun j : Usize => expected.length-j.val)
    (fun j => j.val ≤ expected.length ∧ ∀ k < j.val, words.val[k]! = expected.val[k]!) _ _ _ ?_ ⟨hi,hp⟩
  intro j hj
  obtain ⟨hj,hp⟩ := hj
  unfold trace_prefix_matches_loop.body
  dsimp only
  split
  next h =>
    have hl : j.val < expected.length := h
    apply WP.spec_bind (Slice.index_usize_spec words j (by omega))
    intro a ha
    apply WP.spec_bind (Slice.index_usize_spec expected j hl)
    intro b hb
    split
    next _ => simp
    next he =>
      have hab : a = b := U64.bv_eq_imp_eq a b (BitVec.eq_of_toNat_eq (by simpa using he))
      have hw : a = words.val[j.val]! := by rw [ha,getElem!_pos words.val j.val (by change j.val < words.length; omega)]
      have hx : b = expected.val[j.val]! := by rw [hb,getElem!_pos expected.val j.val hl]
      apply WP.spec_bind (Usize.add_spec (x:=j) (y:=1#usize) (by have := expected.property; scalar_tac))
      intro next hn
      have hn' : next.val = j.val+1 := by simpa using hn
      simp only [WP.spec_ok]
      refine ⟨⟨by omega,?_⟩,by omega⟩
      intro k hk
      by_cases h : k = j.val
      · rw [h,←hw,←hx,hab]
      · exact hp k (by omega)
  next h =>
    have h' : ¬ j.val < expected.length := h
    simp only [WP.spec_ok]
    intro _
    refine ⟨hlen,?_⟩
    intro k hk
    exact hp k (by omega)

theorem trace_prefix_matches_spec (words expected : Words) :
    trace_prefix_matches words expected ⦃ r => r = true → prefixMatches words expected ⦄ := by
  unfold trace_prefix_matches
  dsimp only
  split
  next _ => simp
  next h =>
    have hlen : expected.length ≤ words.length := by simpa using h
    exact prefix_loop_spec words expected 0#usize hlen (by simp) (by intro k hk; simp at hk)

private theorem outputs_loop_spec (words : Words) (indices : Indices) (outputs : Words) (i : Usize)
    (hlen : indices.length = outputs.length) (hi : i.val ≤ indices.length)
    (hp : ∀ k < i.val, indices.val[k]!.val < words.length ∧ words.val[indices.val[k]!.val]! = outputs.val[k]!) :
    trace_outputs_match_loop words indices outputs i ⦃ r => r = true → outputsMatch words indices outputs ⦄ := by
  unfold trace_outputs_match_loop
  apply loop.spec_decr_nat (fun j : Usize => indices.length-j.val)
    (fun j => j.val ≤ indices.length ∧ ∀ k < j.val,
      indices.val[k]!.val < words.length ∧ words.val[indices.val[k]!.val]! = outputs.val[k]!) _ _ _ ?_ ⟨hi,hp⟩
  intro j hj
  obtain ⟨hj,hp⟩ := hj
  unfold trace_outputs_match_loop.body
  dsimp only
  split
  next h =>
    have hl : j.val < indices.length := h
    apply WP.spec_bind (Slice.index_usize_spec indices j hl)
    intro k hk
    split
    next _ => simp
    next h =>
      have hkw : k.val < words.length := by simpa using h
      apply WP.spec_bind (Slice.index_usize_spec words k hkw)
      intro a ha
      apply WP.spec_bind (Slice.index_usize_spec outputs j (by omega))
      intro b hb
      split
      next _ => simp
      next he =>
        have hab : a = b := U64.bv_eq_imp_eq a b (BitVec.eq_of_toNat_eq (by simpa using he))
        have hi' : k = indices.val[j.val]! := by rw [hk,getElem!_pos indices.val j.val hl]
        have hw : a = words.val[k.val]! := by rw [ha,getElem!_pos words.val k.val hkw]
        have hx : b = outputs.val[j.val]! := by rw [hb,getElem!_pos outputs.val j.val (by change j.val < outputs.length; omega)]
        apply WP.spec_bind (Usize.add_spec (x:=j) (y:=1#usize) (by have := indices.property; scalar_tac))
        intro next hn
        have hn' : next.val = j.val+1 := by simpa using hn
        simp only [WP.spec_ok]
        refine ⟨⟨by omega,?_⟩,by omega⟩
        intro n hn
        by_cases h : n = j.val
        · rw [h,←hi',←hw,←hx,hab]
          exact ⟨hkw,rfl⟩
        · exact hp n (by omega)
  next h =>
    have h' : ¬ j.val < indices.length := h
    simp only [WP.spec_ok]
    intro _
    refine ⟨hlen,?_⟩
    intro k hk
    exact hp k (by omega)

theorem trace_outputs_match_spec (words : Words) (indices : Indices) (outputs : Words) :
    trace_outputs_match words indices outputs ⦃ r => r = true → outputsMatch words indices outputs ⦄ := by
  unfold trace_outputs_match
  dsimp only
  split
  next _ => simp
  next h =>
    have hlen : indices.length = outputs.length := by simpa using h
    exact outputs_loop_spec words indices outputs 0#usize hlen (by simp) (by intro k hk; simp at hk)

/-- The arithmetic program is supplied by the verifier, not by the candidate.
    The independent AD program-generation obligation is deliberately separate. -/
def boundTrace (expected : Words) (rows : Rows) (indices : Indices) (words outputs : Words) : Prop :=
  expected.length + rows.length = words.length ∧
  0 < indices.length ∧ indices.length ≤ 1000000 ∧
  prefixMatches words expected ∧ outputsMatch words indices outputs ∧ traceAdmitted words rows

theorem verify_bound_arithmetic_trace_spec (expected : Words) (rows : Rows) (indices : Indices) (words outputs : Words) :
    verify_bound_arithmetic_trace expected rows indices words outputs ⦃ r => r = true → boundTrace expected rows indices words outputs ⦄ := by
  unfold verify_bound_arithmetic_trace
  dsimp only
  split
  next _ => simp
  next h =>
    have hl : rows.length < words.length := by simpa using h
    apply WP.spec_bind (Usize.sub_spec (x:=Slice.len words) (y:=Slice.len rows) (by simpa using hl.le))
    intro n hn
    split
    next _ => simp
    next h =>
      have hlen : expected.length = n.val := by simpa using h
      have hn' : n.val = words.length - rows.length := by simpa using hn.1
      have hsum : expected.length + rows.length = words.length := by omega
      split
      next _ => simp
      next h =>
        have hi : 0 < indices.length := List.length_pos_iff.mpr (by simpa using h)
        split
        next _ => simp
        next h =>
          have hcap : indices.length ≤ 1000000 := by simpa [LIMIT] using h
          apply WP.spec_bind (trace_prefix_matches_spec words expected)
          intro b hb
          split
          next ht =>
            apply WP.spec_bind (trace_outputs_match_spec words indices outputs)
            intro b' hb'
            split
            next ht' =>
              apply WP.spec_mono (verify_arithmetic_trace_spec words rows)
              intro r hr he
              exact ⟨hsum,hi,hcap,hb ht,hb' ht',hr he⟩
            next _ => simp
          next _ => simp

/-- A successful bound certificate connects the numerical error proof to the
    externally requested input words and the exact ordered output registers. -/
theorem bound_trace_export_budget (expected : Words) (rows : Rows) (indices : Indices)
    (words outputs : Words) (rs : Array ℚ)
    (ha : boundTrace expected rows indices words outputs) (hr : computeRadii words rows = some rs) :
    (∀ i < expected.length, traceExact words rows i = wordReal expected.val[i]!.val) ∧
    (∀ i < indices.length, |wordReal outputs.val[i]!.val - traceExact words rows indices.val[i]!.val| ≤ (rs[indices.val[i]!.val]! : ℝ)) := by
  have hbudget := (computed_trace_budget words rows rs ha.2.2.2.2.2 hr).1
  refine ⟨?_,?_⟩
  · intro i hi
    have hl : i < words.length-rows.length := by have := ha.1; omega
    rw [traceExact,ite_eq_left hl,ha.2.2.2.1.2 i hi]
  · intro i hi
    obtain ⟨hb,he⟩ := ha.2.2.2.2.1.2 i hi
    rw [← he]
    exact hbudget _ hb

theorem verify_bound_trace_export_budget (expected : Words) (rows : Rows) (indices : Indices)
    (words outputs : Words) (rs : Array ℚ) (hr : computeRadii words rows = some rs) :
    verify_bound_arithmetic_trace expected rows indices words outputs ⦃ r => r = true →
      (∀ i < expected.length, traceExact words rows i = wordReal expected.val[i]!.val) ∧
      (∀ i < indices.length, |wordReal outputs.val[i]!.val - traceExact words rows indices.val[i]!.val| ≤ (rs[indices.val[i]!.val]! : ℝ)) ⦄ := by
  apply WP.spec_mono (verify_bound_arithmetic_trace_spec expected rows indices words outputs)
  intro r h ht
  exact bound_trace_export_budget expected rows indices words outputs rs (h ht) hr

/-- Combined executable certificate gate. The extracted arithmetic admission
    runs before the exact-rational radius computation. An error in either
    stage never returns a radius table. -/
def certifyBoundBudget (expected : Words) (rows : Rows) (indices : Indices)
    (words outputs : Words) : Result (Option (Array ℚ)) := do
  let valid ← verify_bound_arithmetic_trace expected rows indices words outputs
  if valid then ok (computeRadii words rows) else ok none

theorem certifyBoundBudget_spec (expected : Words) (rows : Rows) (indices : Indices)
    (words outputs : Words) :
    certifyBoundBudget expected rows indices words outputs ⦃ r => ∀ rs, r = some rs →
      boundTrace expected rows indices words outputs ∧
      (∀ i < expected.length, traceExact words rows i = wordReal expected.val[i]!.val) ∧
      (∀ i < indices.length, |wordReal outputs.val[i]!.val - traceExact words rows indices.val[i]!.val| ≤ (rs[indices.val[i]!.val]! : ℝ)) ∧
      (∀ k < rows.length, realDomain rows.val[k]!.op.val
        (traceExact words rows rows.val[k]!.a.val) (traceExact words rows rows.val[k]!.b.val)) ⦄ := by
  unfold certifyBoundBudget
  apply WP.spec_bind (verify_bound_arithmetic_trace_spec expected rows indices words outputs)
  intro b hb
  split
  next ht =>
    simp only [WP.spec_ok]
    intro rs hr
    have ha := hb ht
    obtain ⟨hi,ho⟩ := bound_trace_export_budget expected rows indices words outputs rs ha hr
    exact ⟨ha,hi,ho,(computed_trace_budget words rows rs ha.2.2.2.2.2 hr).2⟩
  next _ => simp

/-- Exact-real meaning of the requested program, independent of all candidate
    intermediate words. The program itself is still supplied by the verifier. -/
noncomputable def programExact (expected : Words) (rows : Rows) (i : Nat) : ℝ :=
  if i < expected.length then wordReal expected.val[i]!.val
  else if _h : rows.val[i-expected.length]!.a.val < i ∧ rows.val[i-expected.length]!.b.val < i ∧ rows.val[i-expected.length]!.c.val < i then
    realOp rows.val[i-expected.length]!.op.val
      (programExact expected rows rows.val[i-expected.length]!.a.val)
      (programExact expected rows rows.val[i-expected.length]!.b.val)
      (programExact expected rows rows.val[i-expected.length]!.c.val)
  else 0
termination_by i
decreasing_by all_goals (dsimp at *; omega)

/-- The trace's exact target cannot be changed by substituting intermediate
    words. Only the fixed program and the exact bound input prefix matter. -/
theorem bound_trace_exact_program (expected : Words) (rows : Rows) (indices : Indices)
    (words outputs : Words) (ha : boundTrace expected rows indices words outputs) :
    ∀ i < words.length, traceExact words rows i = programExact expected rows i := by
  have hlen : words.length-rows.length = expected.length := by have := ha.1; omega
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases h : i < expected.length
    · rw [traceExact,programExact,hlen,ite_eq_left h,ite_eq_left h,ha.2.2.2.1.2 i h]
    · have hk : i-expected.length < rows.length := by have := ha.1; omega
      have hr := ha.2.2.2.2.2.2.2.2 (i-expected.length) hk
      rw [hlen,show expected.length+(i-expected.length)=i by omega] at hr
      obtain ⟨_,hpa,hpb,hpc,_⟩ := hr
      rw [traceExact,programExact,hlen,ite_eq_right h,ite_eq_right h]
      rw [dite_eq_left ⟨hpa,hpb,hpc⟩,dite_eq_left ⟨hpa,hpb,hpc⟩]
      rw [ih _ hpa (by omega),ih _ hpb (by omega),ih _ hpc (by omega)]

/-- The final output guarantee refers only to the externally requested exact
    program, not to an exact target defined using candidate result words. -/
theorem certifyBoundBudget_program_spec (expected : Words) (rows : Rows) (indices : Indices)
    (words outputs : Words) :
    certifyBoundBudget expected rows indices words outputs ⦃ r => ∀ rs, r = some rs →
      (∀ i < indices.length, |wordReal outputs.val[i]!.val - programExact expected rows indices.val[i]!.val| ≤ (rs[indices.val[i]!.val]! : ℝ)) ∧
      (∀ k < rows.length, realDomain rows.val[k]!.op.val
        (programExact expected rows rows.val[k]!.a.val) (programExact expected rows rows.val[k]!.b.val)) ⦄ := by
  apply WP.spec_mono (certifyBoundBudget_spec expected rows indices words outputs)
  intro r hr rs he
  obtain ⟨ha,_,ho,hd⟩ := hr rs he
  have hp := bound_trace_exact_program expected rows indices words outputs ha
  refine ⟨?_,?_⟩
  · intro i hi
    rw [← hp _ (ha.2.2.2.2.1.2 i hi).1]
    exact ho i hi
  · intro k hk
    obtain ⟨hw,hpa,hpb,_,_⟩ := ha.2.2.2.2.2.2.2.2 k hk
    rw [← hp _ (by omega : rows.val[k]!.a.val < words.length),← hp _ (by omega : rows.val[k]!.b.val < words.length)]
    exact hd k hk

end AxiomADResearch.NativeTraceBinding
