import NativeExactSsaExtendedClassical
import NativeExactMatvecSsaCalculus

/-! Independent chain rule for the nine-operator real downstream graph,
    conditional on its primitive domains at the specified real point. -/
namespace AxiomADResearch.NativeExactMatvecSsaExtendedCalculus
open Aeneas Aeneas.Std native_guards
open NativeExactSsaExtendedTraversal (Code)
open NativeExactSsaExtendedCalculus NativeExactSsaExtendedGraphCurves NativeExactSsaExtendedClassical
open NativeExactSsaTransposeCalculus (pairing)
open NativeExactMatvecSsaCalculus (rowsAlong row_perturb_x row_perturb_a)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable def along (rows : Nat) (c : Code) (f : Nat→Curve) : RealForward :=
  realForward (inputCurves f rows) c c.length

theorem downstream_chain (rows : Nat) (c : Code) (f g : Nat→Curve) (s : ℝ)
    (hn : 0<rows+c.length) (hc : TraceOK (inputCurves g rows) c c.length s)
    (hf : ∀ i<rows, DifferentiableAt ℝ (f i) 0) (hb : ∀ i<rows, f i 0=g i s) :
    deriv ((along rows c f).1[rows+c.length-1]!) 0 =
      ∑ i ∈ Finset.range rows, (sweep (along rows c g).2 rows c.length)[i]! s * deriv (f i) 0 := by
  let base := inputCurves g rows
  let alt := inputCurves f rows
  let edges := (realForward base c c.length).2
  let d : Nat→ℝ := fun i=>deriv (realForward alt c c.length).1[i]! (0:ℝ)
  have hbase : base.length=rows := input_curves_length _ _
  have halt : alt.length=rows := input_curves_length _ _
  have hl : base.length=alt.length := hbase.trans halt.symm
  have hb' : ∀ i<base.length, base[i]! s=alt[i]! 0 := by
    intro i hi
    have hi' : i<rows := by omega
    dsimp only [base,alt]
    rw [input_curves_get _ _ _ hi',input_curves_get _ _ _ hi']
    exact (hb i hi').symm
  have hf' : ∀ i<alt.length, DifferentiableAt ℝ alt[i]! 0 := by
    intro i hi
    have hi' : i<rows := by omega
    dsimp only [alt]
    rw [input_curves_get _ _ _ hi']
    exact hf i hi'
  have hlen : edges.length=c.length := (trace_lengths base c c.length).2
  have hchron : ∀ i<edges.length, ∀ e ∈ edges[i]!, e.1<rows+i := by
    intro i hi e he
    rw [hlen] at hi
    change e ∈ (realForward base c c.length).2[i]! at he
    rw [edge_coord _ _ _ _ hi] at he
    have hm : e.1 ∈ targets c.val[i]! := by rw [←coefficient_targets _ (fun k=>(realForward base c i).1[k]!)]; exact List.mem_map.mpr ⟨e,he,rfl⟩
    rw [←hbase]
    exact (hc i hi).1 e.1 hm
  have htan : ∀ i<edges.length, d (rows+i)=(edges[i]!.map (fun e=>e.2 s*d e.1)).sum := by
    intro i hi
    rw [hlen] at hi
    rw [←hbase]
    exact trace_tangent base alt c s 0 c.length i hi hl hb' hc hf'
  have hp := sweep_pairing edges rows c.length d s
    (by rw [hlen]; exact hn) (by rw [hlen]) hchron htan
  rw [show rows+edges.length-c.length=rows from by omega,hlen] at hp
  change d (rows+c.length-1)=∑ i ∈ Finset.range rows, (sweep edges rows c.length)[i]! s*deriv (f i) 0
  rw [←hp]
  unfold pairing
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hd : d i=deriv (f i) 0 := by
    have hh : i<alt.length+0 := by omega
    change deriv (realForward alt c c.length).1[i]! 0=_
    rw [trace_stable alt c i 0 c.length hh (Nat.zero_le _)]
    change deriv alt[i]! 0=_
    dsimp only [alt]
    rw [input_curves_get _ _ _ hi']
  rw [hd]

noncomputable def outputAlong {n : Nat} (rows : Nat) (c : Code)
    (a : ℝ→Nat→Fin n→ℝ) (x : ℝ→Fin n→ℝ) : Curve :=
  (along rows c (rowsAlong a x)).1[rows+c.length-1]!

noncomputable def seedAlong {n : Nat} (rows : Nat) (c : Code)
    (a : ℝ→Nat→Fin n→ℝ) (x : ℝ→Fin n→ℝ) (i : Nat) : Curve :=
  (sweep (along rows c (rowsAlong a x)).2 rows c.length)[i]!

noncomputable def partialX {n : Nat} (rows : Nat) (c : Code)
    (a : ℝ→Nat→Fin n→ℝ) (x : ℝ→Fin n→ℝ) (j : Fin n) (s : ℝ) : ℝ :=
  deriv (outputAlong rows c (fun _=>a s) (fun u k=>x s k+u*(if k=j then 1 else 0))) 0

noncomputable def partialA {n : Nat} (rows : Nat) (c : Code)
    (a : ℝ→Nat→Fin n→ℝ) (x : ℝ→Fin n→ℝ) (i : Nat) (j : Fin n) (s : ℝ) : ℝ :=
  deriv (outputAlong rows c (fun u r k=>a s r k+u*(if r=i ∧ k=j then 1 else 0)) (fun _=>x s)) 0

theorem partial_x_eq {n : Nat} (rows : Nat) (c : Code) (a : ℝ→Nat→Fin n→ℝ) (x : ℝ→Fin n→ℝ)
    (j : Fin n) (s : ℝ) (hn : 0<rows+c.length) (hc : TraceOK (inputCurves (rowsAlong a x) rows) c c.length s) :
    partialX rows c a x j s=∑ i ∈ Finset.range rows, seedAlong rows c a x i s*a s i j := by
  unfold partialX outputAlong
  rw [downstream_chain rows c _ (rowsAlong a x) s hn hc
    (fun i _=>(row_perturb_x (a s) (x s) i j).differentiableAt) (by intro i _; simp [rowsAlong])]
  unfold seedAlong
  apply Finset.sum_congr rfl
  intro i _
  rw [(row_perturb_x (a s) (x s) i j).deriv]

theorem partial_a_eq {n : Nat} (rows : Nat) (c : Code) (a : ℝ→Nat→Fin n→ℝ) (x : ℝ→Fin n→ℝ)
    (i : Nat) (j : Fin n) (s : ℝ) (hi : i<rows) (hn : 0<rows+c.length)
    (hc : TraceOK (inputCurves (rowsAlong a x) rows) c c.length s) :
    partialA rows c a x i j s=seedAlong rows c a x i s*x s j := by
  classical
  unfold partialA outputAlong
  rw [downstream_chain rows c _ (rowsAlong a x) s hn hc
    (fun r _=>(row_perturb_a (a s) (x s) i r j).differentiableAt) (by intro r _; simp [rowsAlong])]
  calc
    _ = ∑ r ∈ Finset.range rows, if r=i then seedAlong rows c a x i s*x s j else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      rw [(row_perturb_a (a s) (x s) i r j).deriv]
      by_cases h : r=i <;> simp [h,seedAlong]
    _ = _ := by simp [hi]

end AxiomADResearch.NativeExactMatvecSsaExtendedCalculus
