import Std

namespace AxiomAD.L4Campaign.MatrixAssembly
set_option autoImplicit false

abbrev Block (Op : Type) := List Op × Nat
abbrev Plan (Op : Type) := List Op × List Nat

def assemble {Op : Type} (per : Nat) (base : Nat) : List (Block Op) → Option (Plan Op)
  | [] => some ([], [])
  | (ops,out)::rest =>
    if ops.length = per ∧ out+1 = base+per then
      (assemble per (base+per) rest).map (fun r => (ops ++ r.1,out::r.2))
    else none

-- An independent indexed contract for every emitted block and output slot.
def validBlocks {Op : Type} (per base : Nat) (bs : List (Block Op)) : Prop :=
  ∀ (i : Nat) (b : Block Op), bs[i]? = some b →
    b.1.length = per ∧ b.2+1 = base+(i+1)*per

theorem valid_cons {Op : Type} (per base : Nat) (b : Block Op) (bs : List (Block Op)) :
    validBlocks per base (b::bs) ↔
    (b.1.length = per ∧ b.2+1 = base+per) ∧ validBlocks per (base+per) bs := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa using h 0 b rfl
    · intro i q hq
      have hh := h (i+1) q (by simpa using hq)
      refine ⟨hh.1,?_⟩
      rw [hh.2,Nat.add_mul]
      omega
  · rintro ⟨hb,ht⟩ i q hq
    cases i with
    | zero =>
      simp at hq
      subst q
      simpa using hb
    | succ i =>
      have hh := ht i q (by simpa using hq)
      refine ⟨hh.1,?_⟩
      rw [hh.2]
      simp only [Nat.add_mul,Nat.one_mul]
      omega

-- Exact acceptance and values; no induction hypothesis about the actual
-- Rust outer adapter is smuggled into this mathematical assembly theorem.
theorem assemble_success {Op : Type} (per base : Nat) (bs : List (Block Op))
    (r : Plan Op) : assemble per base bs = some r ↔
      validBlocks per base bs ∧ r = (bs.flatMap Prod.fst,bs.map Prod.snd) := by
  induction bs generalizing base r with
  | nil => simp [assemble,validBlocks,eq_comm]
  | cons b bs ih =>
    rcases b with ⟨ops,out⟩
    rw [assemble,valid_cons]
    split
    next h =>
      simp only [h,true_and,List.flatMap_cons,List.map_cons]
      cases he : assemble per (base+per) bs with
      | none =>
        have hn : ¬ validBlocks per (base+per) bs := by
          intro hv
          have hs := (ih (base+per) (bs.flatMap Prod.fst,bs.map Prod.snd)).mpr ⟨hv,rfl⟩
          rw [he] at hs
          contradiction
        simp [hn]
      | some z =>
        obtain ⟨hv,hz⟩ := (ih (base+per) z).mp he
        subst z
        simp [hv,eq_comm]
    next h => simp [h]

theorem assemble_rejection {Op : Type} (per base : Nat) (bs : List (Block Op)) :
    assemble per base bs = none ↔ ¬ validBlocks per base bs := by
  constructor
  · intro h hv
    have hs := (assemble_success per base bs (bs.flatMap Prod.fst,bs.map Prod.snd)).mpr ⟨hv,rfl⟩
    rw [h] at hs
    contradiction
  · intro h
    cases he : assemble per base bs with
    | none => rfl
    | some r => exact False.elim (h ((assemble_success per base bs r).mp he).1)

private theorem flat_length {Op : Type} (per base : Nat) (bs : List (Block Op))
    (h : validBlocks per base bs) : (bs.flatMap Prod.fst).length = bs.length * per := by
  induction bs generalizing base with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hb,ht⟩ := (valid_cons per base b bs).mp h
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    rw [hb.1,ih (base+per) ht,Nat.add_mul]
    omega

theorem assemble_extent {Op : Type} (per base : Nat) (bs : List (Block Op))
    (r : Plan Op) (h : assemble per base bs = some r) :
    r.1.length = bs.length * per ∧ r.2.length = bs.length := by
  obtain ⟨hv,hr⟩ := (assemble_success per base bs r).mp h
  subst r
  exact ⟨flat_length per base bs hv, by simp⟩

theorem assemble_output_index {Op : Type} (per base : Nat) (bs : List (Block Op))
    (r : Plan Op) (i out : Nat) (h : assemble per base bs = some r)
    (ho : r.2[i]? = some out) : out+1 = base+(i+1)*per := by
  obtain ⟨hv,hr⟩ := (assemble_success per base bs r).mp h
  subst r
  rw [List.getElem?_map] at ho
  cases hb : bs[i]? with
  | none => simp [hb] at ho
  | some b =>
    simp [hb] at ho
    rw [←ho]
    exact (hv i b hb).2

-- The matrix outer adapter also checks the final cell count and tape extent.
-- This is the list-level contract of those checks, independent of allocation.
def matrixAssemble {Op : Type} (inputs per total cells : Nat) (bs : List (Block Op)) : Option (Plan Op) := do
  let r ← assemble per inputs bs
  if inputs+r.1.length = total ∧ r.2.length = cells then some r else none

theorem matrix_assemble_exact {Op : Type} (inputs per total cells : Nat) (bs : List (Block Op))
    (r : Plan Op) : matrixAssemble inputs per total cells bs = some r ↔
    validBlocks per inputs bs ∧ bs.length = cells ∧ inputs+cells*per = total ∧
      r = (bs.flatMap Prod.fst,bs.map Prod.snd) := by
  unfold matrixAssemble
  change (assemble per inputs bs).bind (fun r => if inputs+r.1.length = total ∧ r.2.length = cells then some r else none) = some r ↔ _
  cases h : assemble per inputs bs with
  | none =>
    have hn := (assemble_rejection per inputs bs).mp h
    simp [hn]
  | some p =>
    obtain ⟨hv,hp⟩ := (assemble_success per inputs bs p).mp h
    obtain ⟨hl,ho⟩ := assemble_extent per inputs bs p h
    simp only [Option.bind_some,hl,ho,hv,true_and]
    by_cases hc : bs.length = cells
    · rw [hc]
      by_cases ht : inputs+cells*per = total <;> simp [ht,hp,eq_comm]
    · simp [hc]

theorem matrix_output_in_bounds {Op : Type} (inputs per total cells : Nat) (bs : List (Block Op))
    (r : Plan Op) (i out : Nat) (hper : 0 < per) (h : matrixAssemble inputs per total cells bs = some r)
    (ho : r.2[i]? = some out) : inputs ≤ out ∧ out < total := by
  obtain ⟨hv,hc,ht,hr⟩ := (matrix_assemble_exact inputs per total cells bs r).mp h
  have ha := (assemble_success per inputs bs r).mpr ⟨hv,hr⟩
  have he := assemble_output_index per inputs bs r i out ha ho
  have hl := (assemble_extent per inputs bs r ha).2
  have hi : i < cells := by
    have hlt : i < r.2.length := List.getElem?_eq_some_iff.mp ho |>.choose
    omega
  have hb : (i+1)*per ≤ cells*per := Nat.mul_le_mul_right per (by omega)
  have hp : per ≤ (i+1)*per := by simpa using Nat.mul_le_mul_right per (show 1 ≤ i+1 by omega)
  omega

end AxiomAD.L4Campaign.MatrixAssembly
