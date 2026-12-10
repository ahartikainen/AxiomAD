import NativeExactSsaSeedProof

namespace AxiomADResearch.NativeExactSsaTransposeCalculus
open Aeneas Aeneas.Std Result native_guards exact_ssa exact_matvec
open NativeExactArithmeticProof NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof NativeExactMatvecProof NativeExactSsaForwardProof NativeExactSsaReverseProof NativeExactSsaSeedProof NativeExactMatvecGraphProof
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

/-- A chronological tape is specified independently of the native traversal. -/
def Chronological (c : Code) (inputs total : Nat) : Prop :=
  ∀ k, inputs ≤ k → k < total →
    let n := c.val[k-inputs]!
    n.left.val < k ∧ n.right.val < k

noncomputable def localT (op : Nat) (u v du dv : ℝ) : ℝ :=
  if op=0 then du+dv else if op=1 then du-dv else du*v+u*dv

noncomputable def pairing (a : List (ℝ→ℝ)) (d : Nat→ℝ) (s : ℝ) (k : Nat) : ℝ :=
  ∑ i ∈ Finset.range k, a[i]! s * d i

theorem set_get (a : List (ℝ→ℝ)) (i j : Nat) (z : ℝ→ℝ)
    (hj : j < a.length) : (a.set i z)[j]! = if j=i then z else a[j]! := by
  have h : j < (a.set i z).length := by simpa using hj
  rw [getElem!_pos (a.set i z) j h,getElem!_pos a j hj]
  by_cases he : j=i
  · subst j; simp
  · rw [ite_eq_right he,List.getElem_set_ne (Ne.symm he)]

theorem pairing_update (a : List (ℝ→ℝ)) (d : Nat→ℝ) (s : ℝ) (k i : Nat) (z : ℝ→ℝ)
    (hi : i < k) (hk : k≤a.length) :
    pairing (a.set i (fun t => a[i]! t+z t)) d s k = pairing a d s k + z s*d i := by
  unfold pairing
  calc
    _ = ∑ j ∈ Finset.range k, (a[j]! s*d j + if j=i then z s*d i else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hb : j < a.length := by have := Finset.mem_range.mp hj; omega
      rw [set_get a i j _ hb]
      by_cases he : j=i
      · subst j; simp; ring
      · simp [he]
    _ = _ := by rw [Finset.sum_add_distrib]; simp [hi]

theorem edge_pair (op : Nat) (f g a : ℝ→ℝ) (s dl dr : ℝ) :
    edgeCurve op false f g a s*dl + edgeCurve op true f g a s*dr =
      a s * localT op (f s) (g s) dl dr := by
  by_cases h0 : op = 0
  · simp [edgeCurve, localT, h0]; ring
  · by_cases h1 : op = 1
    · simp [edgeCurve, localT, h0, h1]; ring
    · simp [edgeCurve, localT, h0, h1]; ring

theorem step_pairing (t a : List (ℝ→ℝ)) (d : Nat→ℝ) (s : ℝ) (n : Instruction) (k : Nat)
    (hl : n.left.val < k) (hr : n.right.val < k) (hk : k < a.length)
    (hd : d k=localT n.op.val (t[n.left.val]! s) (t[n.right.val]! s) (d n.left.val) (d n.right.val)) :
    pairing (curveStep t n k a) d s k = pairing a d s (k+1) := by
  unfold curveStep
  dsimp only
  rw [pairing_update _ d s k _ _ hr (by simp; omega),pairing_update a d s k _ _ hl (by omega)]
  rw [add_assoc,edge_pair,←hd]
  simp [pairing,Finset.sum_range_succ]

theorem reverse_curve_length (t : List (ℝ→ℝ)) (c : Code) (inputs s : Nat) :
    (reverseCurves t c inputs s).length=t.length := by
  induction s with
  | zero => simp [reverseCurves]
  | succ s ih => simp [reverseCurves,curveStep,ih]

theorem initial_pairing (t : List (ℝ→ℝ)) (c : Code) (inputs : Nat) (d : Nat→ℝ) (s : ℝ)
    (hn : 0 < t.length) : pairing (reverseCurves t c inputs 0) d s t.length=d (t.length-1) := by
  simp only [reverseCurves]
  have he : (List.replicate t.length (fun _ : ℝ => (0:ℝ))).set (t.length-1) (fun _ => 1) =
      (List.replicate t.length (fun _ : ℝ => (0:ℝ))).set (t.length-1)
        (fun z => (List.replicate t.length (fun _ : ℝ => (0:ℝ)))[t.length-1]! z+1) := by
    congr 1
    funext z
    have hb : t.length-1<(List.replicate t.length (fun _ : ℝ => (0:ℝ))).length := by simp; omega
    rw [getElem!_pos (List.replicate t.length (fun _ : ℝ => (0:ℝ))) (t.length-1) hb]
    simp
  rw [he,pairing_update _ d s t.length (t.length-1) _ (by omega) (by simp)]
  have hz : pairing (List.replicate t.length (fun _ : ℝ => (0:ℝ))) d s t.length=0 := by
    unfold pairing
    apply Finset.sum_eq_zero
    intro i hi
    have hb : i<(List.replicate t.length (fun _ : ℝ => (0:ℝ))).length := by simpa using Finset.mem_range.mp hi
    rw [getElem!_pos (List.replicate t.length (fun _ : ℝ => (0:ℝ))) i hb]
    simp
  simp [hz]

/-- Global transpose identity for an arbitrary chronological DAG. The pairing
    shrinks as the reverse sweep consumes a node; duplicate edges are both
    included, with no assumption that the references are distinct. -/
theorem reverse_pairing (t : List (ℝ→ℝ)) (c : Code) (inputs q : Nat) (d : Nat→ℝ) (s : ℝ)
    (hn : 0 < t.length) (hsize : inputs+c.length=t.length) (hq : q≤c.length)
    (hc : Chronological c inputs t.length)
    (hd : ∀ k, inputs≤k → k < t.length → let n:=c.val[k-inputs]!;
       d k=localT n.op.val (t[n.left.val]! s) (t[n.right.val]! s) (d n.left.val) (d n.right.val)) :
    pairing (reverseCurves t c inputs q) d s (t.length-q)=d (t.length-1) := by
  induction q with
  | zero => simpa using initial_pairing t c inputs d s hn
  | succ q ih =>
    let k:=t.length-(q+1)
    have hb : inputs≤k := by unfold k; omega
    have hk : k < t.length := by unfold k; omega
    have hh := hc k hb hk
    have hl : k<(reverseCurves t c inputs q).length := by rw [reverse_curve_length]; exact hk
    have he : k+1=t.length-q := by unfold k; omega
    change pairing (curveStep t c.val[k-inputs]! k (reverseCurves t c inputs q)) d s k = _
    rw [step_pairing t _ d s _ k hh.1 hh.2 hl (hd k hb hk),he]
    exact ih (by omega)

theorem basis_pairing (a : List (ℝ→ℝ)) (d : Nat→ℝ) (s : ℝ) (inputs j : Nat)
    (hj : j < inputs) (hd : ∀ i, i < inputs → d i=if i=j then 1 else 0) :
    pairing a d s inputs=a[j]! s := by
  unfold pairing
  calc
    _ = ∑ i ∈ Finset.range inputs, if i=j then a[j]! s else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hd i (Finset.mem_range.mp hi)]
      by_cases he : i=j <;> simp [he]
    _ = _ := by simp [hj]

end AxiomADResearch.NativeExactSsaTransposeCalculus
