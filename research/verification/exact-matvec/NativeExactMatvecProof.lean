import ExactMatvec
import NativeExactDotProof
import NativeExactMatvecCalculus

namespace AxiomADResearch.NativeExactMatvecProof
open Aeneas Aeneas.Std Result ControlFlow native_guards exact_matvec
open NativeExactArithmeticProof NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactArithmeticCalculus NativeExactDotProof
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

abbrev Words := Slice ActiveWord
instance : Inhabited ActiveWord := ⟨⟨0#u64,0#u64⟩⟩

/-- Independent shape admission uses unbounded mathematical natural numbers. -/
abbrev shape (len rows cols row : Nat) : Prop := row < rows ∧ rows * cols = len

theorem row_bounds (len rows cols row : Nat) (h : shape len rows cols row) :
    row * cols + cols ≤ len := by
  have hr := h.1
  have hh := Nat.mul_le_mul_right cols (show row+1 ≤ rows by omega)
  rw [Nat.add_mul, Nat.one_mul, h.2] at hh
  exact hh

def offsetPost (len rows cols row : Usize) (o : Option Usize) : Prop :=
  match o with
  | none => ¬ shape len.val rows.val cols.val row.val
  | some k => shape len.val rows.val cols.val row.val ∧ k.val = row.val * cols.val

theorem row_offset_spec (len rows cols row : Usize) :
    row_offset len rows cols row ⦃ r => offsetPost len rows cols row r ⦄ := by
  unfold row_offset
  split
  next h =>
    have hn : ¬ row.val < rows.val := by scalar_tac
    simp [WP.spec_ok, offsetPost, shape, hn]
  next h =>
    have hr : row.val < rows.val := by scalar_tac
    have hc := Usize.checked_mul_bv_spec rows cols
    have hl : len.val ≤ Usize.max := by scalar_tac
    cases he : Usize.checked_mul rows cols with
    | none =>
      rw [he] at hc
      have hn : rows.val * cols.val ≠ len.val := by omega
      simp [he, Aeneas.Std.lift, WP.spec_ok, offsetPost, shape, hn]
    | some n =>
      rw [he] at hc
      simp only [he,Aeneas.Std.lift]
      apply WP.spec_bind (Pₘ := fun o => o = some n) ((WP.spec_ok (some n)).mpr rfl)
      intro o ho
      subst o
      dsimp only
      split
      next hn =>
        subst n
        have hs : shape len.val rows.val cols.val row.val := ⟨hr,hc.2.1.symm⟩
        have hb := row_bounds _ _ _ _ hs
        have hm : row.val * cols.val ≤ Usize.max := by omega
        apply WP.spec_bind (Usize.mul_spec (x:=row) (y:=cols) hm)
        intro k hk
        exact (WP.spec_ok _).mpr ⟨hs,hk⟩
      next hn =>
        have hne : rows.val * cols.val ≠ len.val := by
          intro eq
          apply hn
          exact UScalar.eq_of_val_eq (hc.2.1.trans eq)
        simp [WP.spec_ok,offsetPost,shape,hne]

abbrev lane (a x : ActiveWord) : exact_dot.DotLane := ⟨a.value,x.value,a.direction,x.direction⟩

abbrev laneAt (a x : Words) (off i : Nat) : exact_dot.DotLane :=
  lane a.val[off+i]! x.val[i]!

noncomputable def rowPrefix (a x : Words) (off : Nat) : Nat → Option Pair → Prop
  | 0 => Return (0#u64,0#u64)
  | k+1 => RBind (rowPrefix a x off k) (fun acc => stepPolicy (laneAt a x off k) acc)

theorem prefix_unique (a x : Words) (off k : Nat) : Functional (rowPrefix a x off k) := by
  induction k with
  | zero => exact return_functional _
  | succ k ih => exact rbind_functional ih (fun acc => step_functional _ acc)

theorem prefix_failure (a x : Words) (off k l : Nat) (h : k ≤ l)
    (hp : rowPrefix a x off k none) : rowPrefix a x off l none := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simpa using hp
  | succ d ih =>
    change RBind (rowPrefix a x off (k+d)) (fun acc => stepPolicy (laneAt a x off (k+d)) acc) none
    exact ⟨none,ih (by omega),rfl⟩

theorem row_step_spec (a x : ActiveWord) (acc : Pair) :
    row_step a x acc ⦃ r => stepPolicy (lane a x) acc r ⦄ := by
  exact step_policy (lane a x) acc

/-- Both slice accesses and every machine index addition are bounded by the
    validated row extent; the loop terminates even for arbitrary word data. -/
theorem row_loop_spec (a x : Words) (off : Usize) (hb : off.val+x.length ≤ a.length) :
    exact_matvec_row_loop a x off 0#usize (0#u64,0#u64) ⦃ r => rowPrefix a x off.val x.length r ⦄ := by
  unfold exact_matvec_row_loop
  apply loop.spec_decr_nat (fun p : Usize × Pair => x.length-p.1.val)
    (fun p => p.1.val ≤ x.length ∧ rowPrefix a x off.val p.1.val (some p.2))
    _ _ _ ?_ ?_
  · rintro ⟨i,acc⟩ hi
    dsimp only at hi ⊢
    unfold exact_matvec_row_loop.body
    dsimp only
    split
    next h =>
      have hx : i.val < x.length := h
      have ha : off.val+i.val < a.length := by omega
      have hm : off.val+i.val ≤ Usize.max := by have := a.property; scalar_tac
      apply WP.spec_bind (Usize.add_spec (x:=off) (y:=i) hm)
      intro j hj
      have hj' : j.val=off.val+i.val := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec a j (by omega))
      intro av hav
      apply WP.spec_bind (Slice.index_usize_spec x i hx)
      intro xv hxv
      have he : laneAt a x off.val i.val = lane av xv := by
        have ha' : off.val+i.val < a.val.length := ha
        have hx' : i.val < x.val.length := hx
        unfold laneAt
        rw [getElem!_pos a.val (off.val+i.val) ha',getElem!_pos x.val i.val hx']
        have haeq : a.val[off.val+i.val] = av := by simpa only [hj'] using hav.symm
        rw [haeq,← hxv]
      apply WP.spec_bind (row_step_spec av xv acc)
      intro r hr
      rw [← he] at hr
      cases r with
      | none =>
        apply (WP.spec_ok _).mpr
        exact prefix_failure a x off.val (i.val+1) x.length (by omega) ⟨some acc,hi.2,hr⟩
      | some z =>
        have hm' : i.val+(1#usize).val ≤ Usize.max := by have := x.property; scalar_tac
        apply WP.spec_bind (Usize.add_spec (x:=i) (y:=1#usize) hm')
        intro j' hj''
        have he' : j'.val=i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_⟩,by omega⟩
        rw [he']
        exact ⟨some acc,hi.2,hr⟩
    next h =>
      have hn : x.length ≤ i.val := by scalar_tac
      have he : i.val=x.length := by omega
      apply (WP.spec_ok _).mpr
      simpa only [← he] using hi.2
  · exact ⟨by simp,rfl⟩

def rowPolicy (a x : Words) (rows row : Usize) (r : Option Pair) : Prop :=
  if shape a.length rows.val x.length row.val then rowPrefix a x (row.val*x.length) x.length r
  else r = none

theorem row_functional (a x : Words) (rows row : Usize) : Functional (rowPolicy a x rows row) := by
  unfold rowPolicy
  split
  · exact prefix_unique _ _ _ _
  · intro r s hr hs
    exact hr.trans hs.symm

theorem row_policy (a x : Words) (rows row : Usize) :
    exact_matvec_row a x rows row ⦃ r => rowPolicy a x rows row r ⦄ := by
  unfold exact_matvec_row
  dsimp only
  apply WP.spec_bind (row_offset_spec (Slice.len a) rows (Slice.len x) row)
  intro o ho
  cases o with
  | none =>
    apply (WP.spec_ok _).mpr
    have hn : ¬ shape a.length rows.val x.length row.val := ho
    simp [rowPolicy,hn]
  | some off =>
    have hs : shape a.length rows.val x.length row.val ∧ off.val=row.val*x.length := ho
    have hb : off.val+x.length ≤ a.length := by rw [hs.2]; exact row_bounds _ _ _ _ hs.1
    apply WP.spec_mono (row_loop_spec a x off hb)
    intro r hr
    simpa only [rowPolicy, ite_eq_left hs.1, hs.2] using hr

noncomputable def prefixV (a x : Words) (off k : Nat) : ℚ := ∑ i : Fin k, laneValue (laneAt a x off i.val)
noncomputable def prefixT (a x : Words) (off k : Nat) : ℚ := ∑ i : Fin k, laneTangent (laneAt a x off i.val)

theorem prefix_value (a x : Words) (off k : Nat) (z : Pair)
    (hp : rowPrefix a x off k (some z)) :
    (∀ i < k, laneFinite (laneAt a x off i)) ∧
    wordDecode z.1 = some (prefixV a x off k) ∧
    wordDecode z.2 = some (prefixT a x off k) := by
  induction k generalizing z with
  | zero =>
    have he : z = (0#u64,0#u64) := Option.some.inj hp
    subst z
    simp [prefixV,prefixT,decode_zero]
  | succ k ih =>
    obtain ⟨o,ho,hr⟩ := hp
    cases o with
    | none => contradiction
    | some acc =>
      obtain ⟨hl,hv,ht⟩ := ih acc ho
      obtain ⟨⟨p,hp'⟩,hv',ht'⟩ := step_value (laneAt a x off k) acc z _ _ hv ht hr
      refine ⟨?_,?_,?_⟩
      · intro i hi
        by_cases he : i=k
        · subst i; exact (lane_value _ p hp').1
        · exact hl i (by omega)
      · simpa only [prefixV,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last] using hv'
      · simpa only [prefixT,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last] using ht'

noncomputable def matrixReal (a x : Words) (rows : Nat) (field : ActiveWord → U64) : Fin rows → Fin x.length → ℝ :=
  fun r c => (qword (field a.val[r.val*x.length+c.val]!) : ℚ)
noncomputable def vectorReal (x : Words) (field : ActiveWord → U64) : Fin x.length → ℝ :=
  fun c => (qword (field x.val[c.val]!) : ℚ)

theorem decoded_value (a x : Words) (rows : Nat) (r : Fin rows) :
    (prefixV a x (r.val*x.length) x.length : ℝ) = NativeExactMatvecCalculus.model
      (matrixReal a x rows ActiveWord.value) (vectorReal x ActiveWord.value) r := by
  simp [prefixV,laneValue,laneAt,lane,matrixReal,vectorReal,NativeExactMatvecCalculus.model,Rat.cast_sum]

theorem decoded_tangent (a x : Words) (rows : Nat) (r : Fin rows) :
    (prefixT a x (r.val*x.length) x.length : ℝ) = NativeExactMatvecCalculus.tangent
      (matrixReal a x rows ActiveWord.value) (matrixReal a x rows ActiveWord.direction)
      (vectorReal x ActiveWord.value) (vectorReal x ActiveWord.direction) r := by
  simp [prefixT,laneTangent,laneAt,lane,matrixReal,vectorReal,NativeExactMatvecCalculus.tangent,Rat.cast_sum]

def rowPost (a x : Words) (rows row : Usize) (r : Option Pair) : Prop :=
  ∀ z, r=some z → ∃ h : shape a.length rows.val x.length row.val,
    (∀ i < x.length, laneFinite (laneAt a x (row.val*x.length) i)) ∧
    wordDecode z.1 = some (prefixV a x (row.val*x.length) x.length) ∧
    wordDecode z.2 = some (prefixT a x (row.val*x.length) x.length) ∧
    (prefixV a x (row.val*x.length) x.length : ℝ) = NativeExactMatvecCalculus.model
      (matrixReal a x rows.val ActiveWord.value) (vectorReal x ActiveWord.value) ⟨row.val,h.1⟩ ∧
    HasDerivAt (fun t : ℝ => NativeExactMatvecCalculus.model
      (fun r c => matrixReal a x rows.val ActiveWord.value r c+t*matrixReal a x rows.val ActiveWord.direction r c)
      (fun c => vectorReal x ActiveWord.value c+t*vectorReal x ActiveWord.direction c)
      ⟨row.val,h.1⟩) (prefixT a x (row.val*x.length) x.length : ℝ) 0

theorem row_policy_value (a x : Words) (rows row : Usize) (r : Option Pair)
    (hp : rowPolicy a x rows row r) : rowPost a x rows row r := by
  intro z hz
  subst r
  unfold rowPolicy at hp
  split at hp
  next hs =>
    obtain ⟨hf,hv,ht⟩ := prefix_value a x _ _ z hp
    refine ⟨hs,hf,hv,ht,decoded_value a x rows.val ⟨row.val,hs.1⟩,?_⟩
    rw [decoded_tangent a x rows.val ⟨row.val,hs.1⟩]
    exact NativeExactMatvecCalculus.model_row_jvp _ _ _ _ _
  next hs => contradiction

/-- Actual Rust matrix-vector row, with no external shape or finiteness
    premises: total unique rejection/admission, value and classical JVP. -/
theorem row_complete (a x : Words) (rows row : Usize) :
    CompletePolicyRefinement (exact_matvec_row a x rows row) (rowPolicy a x rows row) (rowPost a x rows row) := by
  apply complete_policy_refinement _ (row_functional a x rows row)
  apply WP.spec_mono (row_policy a x rows row)
  intro r hr
  exact ⟨hr,row_policy_value a x rows row r hr⟩

end AxiomADResearch.NativeExactMatvecProof
