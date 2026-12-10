import NativeExactSsaClassicalProof

/-! Independent classical chain rule for a scalar chronological graph whose
    leaves are matrix-vector rows. Matrix and vector coordinates are shared. -/
namespace AxiomADResearch.NativeExactMatvecSsaCalculus
open Aeneas Aeneas.Std native_guards exact_ssa exact_matvec
open NativeExactSsaForwardProof NativeExactSsaSeedProof NativeExactSsaTransposeCalculus
open NativeExactSsaClassicalProof NativeExactMatvecGraphProof
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- The derivative of the independently evaluated graph along any input curve,
    expressed via the global transpose invariant. -/
theorem downstream_chain (rows : Nat) (c : Code) (f g : Nat → ℝ → ℝ) (s : ℝ)
    (hn : 0 < rows+c.length) (hc : Chronological c rows (rows+c.length))
    (hf : ∀ i, DifferentiableAt ℝ (f i) 0) (hb : ∀ i, f i 0=g i s) :
    deriv ((along rows c f (rows+c.length))[rows+c.length-1]!) 0 =
      ∑ i ∈ Finset.range rows, (reverseCurves (along rows c g (rows+c.length)) c rows c.length)[i]! s * deriv (f i) 0 := by
  let t := along rows c g (rows+c.length)
  let b := along rows c f (rows+c.length)
  let d : Nat → ℝ := fun i => deriv b[i]! 0
  have ht : t.length=rows+c.length := along_length _ _ _ _
  have he : ∀ i, i < rows+c.length → b[i]! 0=t[i]! s := along_agree rows c f g 0 s hb _ hc
  have hd : ∀ k, rows≤k → k<t.length → let n:=c.val[k-rows]!;
      d k=localT n.op.val (t[n.left.val]! s) (t[n.right.val]! s) (d n.left.val) (d n.right.val) := by
    intro k hi hk
    have hk' : k<rows+c.length := by omega
    have h := along_tangent rows c f 0 _ k hc hf hi hk'
    have hb' := hc k hi hk'
    dsimp only at h hb' ⊢
    change d k=localT _ _ _ _ _ at h
    rw [he _ (by omega),he _ (by omega)] at h
    exact h
  have h := reverse_pairing t c rows c.length d s (by omega) ht.symm (by omega) (by rwa [ht]) hd
  have hsub : t.length-c.length=rows := by omega
  rw [hsub,ht] at h
  change d (rows+c.length-1) = ∑ i ∈ Finset.range rows, (reverseCurves t c rows c.length)[i]! s * deriv (f i) 0
  rw [←h]
  unfold pairing
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hi'' : i<rows+c.length := by omega
  have hd' : d i=deriv (f i) 0 := by
    change deriv ((along rows c f (rows+c.length))[i]!) 0 = _
    rw [along_coord rows c f _ i hi'' hc,ite_eq_left hi']
  rw [hd']

/-- Matrix rows are ordinary mathematical sums, not the native word evaluator. -/
noncomputable def rowsAlong {n : Nat} (a : ℝ → Nat → Fin n → ℝ) (x : ℝ → Fin n → ℝ)
    (i : Nat) (s : ℝ) : ℝ := ∑ j, a s i j * x s j

noncomputable def outputAlong {n : Nat} (rows : Nat) (c : Code)
    (a : ℝ → Nat → Fin n → ℝ) (x : ℝ → Fin n → ℝ) : ℝ → ℝ :=
  (along rows c (rowsAlong a x) (rows+c.length))[rows+c.length-1]!

noncomputable def seedAlong {n : Nat} (rows : Nat) (c : Code)
    (a : ℝ → Nat → Fin n → ℝ) (x : ℝ → Fin n → ℝ) (i : Nat) : ℝ → ℝ :=
  (reverseCurves (along rows c (rowsAlong a x) (rows+c.length)) c rows c.length)[i]!

/-- Classical partial derivatives use a new perturbation variable, holding all
    other coordinates fixed at the point on the original input path. -/
noncomputable def partialX {n : Nat} (rows : Nat) (c : Code)
    (a : ℝ → Nat → Fin n → ℝ) (x : ℝ → Fin n → ℝ) (j : Fin n) (s : ℝ) : ℝ :=
  deriv (outputAlong rows c (fun _ => a s) (fun u k => x s k+u*(if k=j then 1 else 0))) 0

noncomputable def partialA {n : Nat} (rows : Nat) (c : Code)
    (a : ℝ → Nat → Fin n → ℝ) (x : ℝ → Fin n → ℝ) (i : Nat) (j : Fin n) (s : ℝ) : ℝ :=
  deriv (outputAlong rows c (fun u r k => a s r k+u*(if r=i ∧ k=j then 1 else 0)) (fun _ => x s)) 0

theorem row_perturb_x {n : Nat} (a : Nat → Fin n → ℝ) (x : Fin n → ℝ) (i : Nat) (j : Fin n) :
    HasDerivAt (rowsAlong (fun _ => a) (fun u k => x k+u*(if k=j then 1 else 0)) i) (a i j) 0 := by
  classical
  have h := NativeExactMatvecCalculus.model_row_jvp (m:=1) (fun _ => a i) (fun _ _ => 0) x
    (fun k => if k=j then 1 else 0) 0
  change HasDerivAt (fun t : ℝ => ∑ k, a i k * (x k+t*(if k=j then 1 else 0))) (a i j) 0
  simpa [NativeExactMatvecCalculus.model,NativeExactMatvecCalculus.tangent,mul_ite] using h

theorem row_perturb_a {n : Nat} (a : Nat → Fin n → ℝ) (x : Fin n → ℝ) (i r : Nat) (j : Fin n) :
    HasDerivAt (rowsAlong (fun u k l => a k l+u*(if k=i ∧ l=j then 1 else 0)) (fun _ => x) r)
      (if r=i then x j else 0) 0 := by
  classical
  have h := NativeExactMatvecCalculus.model_row_jvp (m:=1) (fun _ => a r)
    (fun _ k => if r=i ∧ k=j then 1 else 0) x (fun _ => 0) 0
  change HasDerivAt (fun t : ℝ => ∑ k, (a r k+t*(if r=i ∧ k=j then 1 else 0))*x k) (if r=i then x j else 0) 0
  by_cases hr : r=i <;> simpa [NativeExactMatvecCalculus.model,NativeExactMatvecCalculus.tangent,hr,ite_mul] using h

theorem partial_x_eq {n : Nat} (rows : Nat) (c : Code) (a : ℝ → Nat → Fin n → ℝ) (x : ℝ → Fin n → ℝ)
    (j : Fin n) (s : ℝ) (hn : 0<rows+c.length) (hc : Chronological c rows (rows+c.length)) :
    partialX rows c a x j s = ∑ i ∈ Finset.range rows, seedAlong rows c a x i s * a s i j := by
  unfold partialX outputAlong
  rw [downstream_chain rows c _ (rowsAlong a x) s hn hc
    (fun i => (row_perturb_x (a s) (x s) i j).differentiableAt) (by intro i; simp [rowsAlong])]
  unfold seedAlong
  apply Finset.sum_congr rfl
  intro i _
  rw [(row_perturb_x (a s) (x s) i j).deriv]

theorem partial_a_eq {n : Nat} (rows : Nat) (c : Code) (a : ℝ → Nat → Fin n → ℝ) (x : ℝ → Fin n → ℝ)
    (i : Nat) (j : Fin n) (s : ℝ) (hi : i<rows) (hn : 0<rows+c.length) (hc : Chronological c rows (rows+c.length)) :
    partialA rows c a x i j s = seedAlong rows c a x i s * x s j := by
  classical
  unfold partialA outputAlong
  rw [downstream_chain rows c _ (rowsAlong a x) s hn hc
    (fun r => (row_perturb_a (a s) (x s) i r j).differentiableAt) (by intro r; simp [rowsAlong])]
  calc
    _ = ∑ r ∈ Finset.range rows, if r=i then seedAlong rows c a x i s * x s j else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      rw [(row_perturb_a (a s) (x s) i r j).deriv]
      by_cases h : r=i <;> simp [h,seedAlong]
    _ = _ := by simp [hi]

end AxiomADResearch.NativeExactMatvecSsaCalculus
