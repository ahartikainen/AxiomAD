import NativeSignedError

namespace AxiomADResearch.NativeArithmeticTrace
open Aeneas Aeneas.Std Result ControlFlow native_guards NativeBinary64Dispatch NativeBinary64Cells NativeSignedError

local instance : Inhabited ArithmeticTraceRow := ⟨⟨0#u8,0#usize,0#usize,0#usize⟩⟩

abbrev Words := Slice U64
abbrev Rows := Slice ArithmeticTraceRow

def finite (w : U64) : Prop := w.val / 4503599627370496 % 2048 ≠ 2047

def rowAdmitted (words : Words) (output : Nat) (r : ArithmeticTraceRow) : Prop :=
  output < words.length ∧ r.a.val < output ∧ r.b.val < output ∧ r.c.val < output ∧
  wordCertificate r.op.val words.val[r.a.val]!.val words.val[r.b.val]!.val
    words.val[r.c.val]!.val words.val[output]!.val

theorem certify_trace_row_spec (words : Words) (output : Usize) (r : ArithmeticTraceRow) :
    certify_trace_row words output r ⦃ b => b = true → rowAdmitted words output.val r ⦄ := by
  unfold certify_trace_row
  dsimp only
  split
  next _ => simp
  next h =>
    have ho : output.val < words.length := by simpa using h
    split
    next _ => simp
    next h =>
      have ha : r.a.val < output.val := by simpa using h
      split
      next _ => simp
      next h =>
        have hb : r.b.val < output.val := by simpa using h
        split
        next _ => simp
        next h =>
          have hc : r.c.val < output.val := by simpa using h
          apply WP.spec_bind (Slice.index_usize_spec words r.a (by omega))
          intro a h'a
          apply WP.spec_bind (Slice.index_usize_spec words r.b (by omega))
          intro b h'b
          apply WP.spec_bind (Slice.index_usize_spec words r.c (by omega))
          intro c h'c
          apply WP.spec_bind (Slice.index_usize_spec words output ho)
          intro o h'o
          apply WP.spec_mono (certify_scalar_word_spec r.op a b c o)
          intro result hr ht
          refine ⟨ho,ha,hb,hc,?_⟩
          have aa : a = words.val[r.a.val]! := by rw [h'a, getElem!_pos words.val r.a.val (by change r.a.val < words.length; omega)]
          have bb : b = words.val[r.b.val]! := by rw [h'b, getElem!_pos words.val r.b.val (by change r.b.val < words.length; omega)]
          have cc : c = words.val[r.c.val]! := by rw [h'c, getElem!_pos words.val r.c.val (by change r.c.val < words.length; omega)]
          have oo : o = words.val[output.val]! := by rw [h'o, getElem!_pos words.val output.val ho]
          simpa only [aa,bb,cc,oo] using hr ht

private theorem inputs_loop_spec (words : Words) (inputs i : Usize)
    (hi : i.val ≤ inputs.val) (hb : inputs.val ≤ words.length)
    (hp : ∀ k < i.val, finite words.val[k]!) :
    trace_inputs_finite_loop words inputs i ⦃ b => b = true → ∀ k < inputs.val, finite words.val[k]! ⦄ := by
  unfold trace_inputs_finite_loop
  apply loop.spec_decr_nat (fun j : Usize => inputs.val-j.val)
    (fun j => j.val ≤ inputs.val ∧ ∀ k < j.val, finite words.val[k]!) _ _ _ ?_ ⟨hi,hp⟩
  intro j hj
  obtain ⟨hj,hp⟩ := hj
  unfold trace_inputs_finite_loop.body
  split
  next h =>
    have hl : j.val < inputs.val := h
    apply WP.spec_bind (Slice.index_usize_spec words j (by omega))
    intro w hw
    apply WP.spec_bind (AxiomADResearch.NativeGuards.finite_word_spec w)
    intro b hb'
    split
    next ht =>
      have hf : finite words.val[j.val]! := by
        have hh : w = words.val[j.val]! := by rw [hw,getElem!_pos words.val j.val (by change j.val < words.length; omega)]
        have he : b = true := ht
        rw [he,hh] at hb'
        unfold finite
        exact of_decide_eq_true hb'.symm
      apply WP.spec_bind (Usize.add_spec (x:=j) (y:=1#usize) (by scalar_tac))
      intro next hn
      have hn' : next.val = j.val+1 := by simpa using hn
      simp only [WP.spec_ok]
      refine ⟨⟨by omega,?_⟩,by omega⟩
      intro k hk
      by_cases he : k = j.val
      · simpa only [he] using hf
      · exact hp k (by omega)
    next _ => simp
  next h =>
    have h' : ¬ j.val < inputs.val := h
    simp only [WP.spec_ok]
    intro _ k hk
    exact hp k (by omega)

theorem trace_inputs_finite_spec (words : Words) (inputs : Usize) :
    trace_inputs_finite words inputs ⦃ b => b = true → inputs.val ≤ words.length ∧ ∀ k < inputs.val, finite words.val[k]! ⦄ := by
  unfold trace_inputs_finite
  dsimp only
  split
  next _ => simp
  next h =>
    have hb : inputs.val ≤ words.length := by simpa using h
    apply WP.spec_mono (inputs_loop_spec words inputs 0#usize (by simp) hb (by intro k hk; simp at hk))
    intro b h ht
    exact ⟨hb,h ht⟩

private theorem rows_loop_spec (words : Words) (rows : Rows) (inputs j : Usize)
    (hb : inputs.val + rows.length = words.length) (hj : j.val ≤ rows.length)
    (hp : ∀ k < j.val, rowAdmitted words (inputs.val+k) rows.val[k]!) :
    certify_trace_rows_loop words rows inputs j ⦃ b => b = true →
      ∀ k < rows.length, rowAdmitted words (inputs.val+k) rows.val[k]! ⦄ := by
  unfold certify_trace_rows_loop
  apply loop.spec_decr_nat (fun i : Usize => rows.length-i.val)
    (fun i => i.val ≤ rows.length ∧ ∀ k < i.val, rowAdmitted words (inputs.val+k) rows.val[k]!) _ _ _ ?_ ⟨hj,hp⟩
  intro i hi
  obtain ⟨hi,hp⟩ := hi
  unfold certify_trace_rows_loop.body
  dsimp only
  split
  next h =>
    have hl : i.val < rows.length := by simpa using h
    apply WP.spec_bind (Usize.add_spec (x:=inputs) (y:=i) (by have := words.property; scalar_tac))
    intro output ho
    apply WP.spec_bind (Slice.index_usize_spec rows i hl)
    intro row hr
    apply WP.spec_bind (certify_trace_row_spec words output row)
    intro b hb'
    split
    next ht =>
      have hh : row = rows.val[i.val]! := by rw [hr,getElem!_pos rows.val i.val hl]
      have hrow : rowAdmitted words (inputs.val+i.val) rows.val[i.val]! := by simpa only [ho,hh] using hb' ht
      apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) (by have := rows.property; scalar_tac))
      intro next hn
      have hn' : next.val = i.val+1 := by simpa using hn
      simp only [WP.spec_ok]
      refine ⟨⟨by omega,?_⟩,by omega⟩
      intro k hk
      by_cases he : k = i.val
      · simpa only [he] using hrow
      · exact hp k (by omega)
    next _ => simp
  next h =>
    have h' : ¬ i.val < rows.length := by simpa using h
    simp only [WP.spec_ok]
    intro _ k hk
    exact hp k (by omega)

theorem certify_trace_rows_spec (words : Words) (rows : Rows) (inputs : Usize) :
    certify_trace_rows words rows inputs ⦃ b => b = true →
      inputs.val + rows.length = words.length ∧ ∀ k < rows.length, rowAdmitted words (inputs.val+k) rows.val[k]! ⦄ := by
  unfold certify_trace_rows
  dsimp only
  split
  next _ => simp
  next h =>
    have hb : inputs.val ≤ words.length := by simpa using h
    apply WP.spec_bind (Usize.sub_spec (x:=Slice.len words) (y:=inputs) (by simpa using hb))
    intro n hn
    split
    next _ => simp
    next h =>
      have hh : rows.length = n.val := by simpa using h
      have hlen : rows.length = words.length-inputs.val := by rw [hh]; exact hn.1
      have hsum : inputs.val+rows.length=words.length := by omega
      apply WP.spec_mono (rows_loop_spec words rows inputs 0#usize hsum (by simp) (by intro k hk; simp at hk))
      intro b h ht
      exact ⟨hsum,h ht⟩

def traceAdmitted (words : Words) (rows : Rows) : Prop :=
  let inputs := words.length-rows.length
  0 < inputs ∧ words.length ≤ 1000000 ∧
  (∀ k < inputs, finite words.val[k]!) ∧
  ∀ k < rows.length, rowAdmitted words (inputs+k) rows.val[k]!

/-- The actual public checker validates every supplied input and every row of
    an arbitrary-length straight-line trace. There is no assumption about
    the candidate producer, and all dependency indices strictly precede the
    checked result. This is a raw arithmetic trace, not yet an AD tape proof. -/
theorem verify_arithmetic_trace_spec (words : Words) (rows : Rows) :
    verify_arithmetic_trace words rows ⦃ b => b = true → traceAdmitted words rows ⦄ := by
  unfold verify_arithmetic_trace
  dsimp only
  split
  next _ => simp
  next h =>
    have hl : rows.length < words.length := by simpa using h
    split
    next _ => simp
    next h =>
      have hcap : words.length ≤ 1000000 := by simpa [LIMIT] using h
      apply WP.spec_bind (Usize.sub_spec (x:=Slice.len words) (y:=Slice.len rows) (by simpa using hl.le))
      intro inputs hi
      have hi' : inputs.val = words.length-rows.length := by simpa using hi.1
      apply WP.spec_bind (trace_inputs_finite_spec words inputs)
      intro b hb
      split
      next ht =>
        apply WP.spec_mono (certify_trace_rows_spec words rows inputs)
        intro r hr he
        refine ⟨by omega,hcap,?_,?_⟩
        · simpa only [hi'] using (hb ht).2
        · simpa only [hi'] using (hr he).2
      next _ => simp

end AxiomADResearch.NativeArithmeticTrace
