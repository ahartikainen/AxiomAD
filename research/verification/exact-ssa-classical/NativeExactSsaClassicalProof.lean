import NativeExactSsaTransposeCalculus

namespace AxiomADResearch.NativeExactSsaClassicalProof
open Aeneas Aeneas.Std Result native_guards exact_ssa exact_matvec
open NativeExactArithmeticProof NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof NativeExactMatvecProof NativeExactSsaForwardProof NativeExactSsaReverseProof NativeExactSsaSeedProof NativeExactMatvecGraphProof NativeExactSsaTransposeCalculus
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

/-- Independent evaluator on arbitrary real curves, not constrained to binary64 inputs. -/
noncomputable def along (inputs : Nat) (c : Code) (f : Nat→ℝ→ℝ) : Nat → List (ℝ→ℝ)
  | 0 => []
  | k+1 => let t:=along inputs c f k
           if k < inputs then t++[f k]
           else let n:=c.val[k-inputs]!
                t++[fun s => realNode n.op.val (t[n.left.val]! s) (t[n.right.val]! s)]

theorem along_length (inputs : Nat) (c : Code) (f : Nat→ℝ→ℝ) (k : Nat) :
    (along inputs c f k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [along]; split <;> simp [ih]

theorem along_old (inputs : Nat) (c : Code) (f : Nat→ℝ→ℝ) (k j : Nat) (hj : j < k) :
    (along inputs c f (k+1))[j]! = (along inputs c f k)[j]! := by
  simp only [along]
  split <;> rw [List.getElem!_append_left _ _ _ (by rw [along_length]; exact hj)]

theorem along_last (inputs : Nat) (c : Code) (f : Nat→ℝ→ℝ) (k : Nat) :
    (along inputs c f (k+1))[k]! = if k < inputs then f k else
      let n:=c.val[k-inputs]!
      fun s => realNode n.op.val ((along inputs c f k)[n.left.val]! s) ((along inputs c f k)[n.right.val]! s) := by
  simp only [along]
  split <;> rw [List.getElem!_append_right _ _ _ (by rw [along_length])] <;> simp [along_length]

theorem along_stable (inputs : Nat) (c : Code) (f : Nat→ℝ→ℝ) (j k total : Nat) (hj : j < k) (hk : k≤total) :
    (along inputs c f total)[j]! = (along inputs c f k)[j]! := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.add_succ,along_old inputs c f (k+d) j (by omega),ih (by omega)]

theorem along_coord (inputs : Nat) (c : Code) (f : Nat→ℝ→ℝ) (total k : Nat)
    (hk : k < total) (hc : Chronological c inputs total) :
    (along inputs c f total)[k]! = if k < inputs then f k else
      let n:=c.val[k-inputs]!
      fun s => realNode n.op.val ((along inputs c f total)[n.left.val]! s) ((along inputs c f total)[n.right.val]! s) := by
  rw [along_stable inputs c f k (k+1) total (by omega) (by omega),along_last]
  split
  · rfl
  next h =>
    have hb := hc k (by omega) hk
    dsimp only at hb ⊢
    rw [along_stable inputs c f _ k total hb.1 (by omega),along_stable inputs c f _ k total hb.2 (by omega)]

theorem along_base (x : Words) (c : Code) (k : Nat) :
    along x.length c (fun i => inputCurve x.val[i]!) k = curvePrefix x c k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [along,curvePrefix,ih]

theorem along_agree (inputs : Nat) (c : Code) (f g : Nat→ℝ→ℝ) (s u : ℝ)
    (h : ∀ i, f i s=g i u) (k : Nat) (hc : Chronological c inputs k) :
    ∀ j, j < k → (along inputs c f k)[j]! s=(along inputs c g k)[j]! u := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    have hc' : Chronological c inputs k := by intro j h1 h2; exact hc j h1 (by omega)
    intro j hj
    by_cases hj' : j < k
    · rw [along_old inputs c f k j hj',along_old inputs c g k j hj']; exact ih hc' j hj'
    · have he : j=k := by omega
      subst j
      rw [along_last,along_last]
      split
      · exact h k
      next hnot =>
        have hidx := hc k (by omega) (by omega)
        dsimp only at hidx ⊢
        rw [ih hc' _ hidx.1, ih hc' _ hidx.2]

theorem along_differentiable (inputs : Nat) (c : Code) (f : Nat→ℝ→ℝ) (s : ℝ)
    (hf : ∀ i, DifferentiableAt ℝ (f i) s) (k : Nat) (hc : Chronological c inputs k) :
    ∀ j, j < k → DifferentiableAt ℝ (along inputs c f k)[j]! s := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    have hc' : Chronological c inputs k := by intro j h1 h2; exact hc j h1 (by omega)
    intro j hj
    by_cases hj' : j < k
    · rw [along_old inputs c f k j hj']; exact ih hc' j hj'
    · have he : j=k := by omega
      subst j
      rw [along_last]
      split
      · exact hf k
      next h =>
        have hb := hc k (by omega) (by omega)
        dsimp only at hb ⊢
        have hl := ih hc' _ hb.1
        have hr := ih hc' _ hb.2
        unfold realNode
        split
        · exact hl.add hr
        · split
          · exact hl.sub hr
          · exact hl.mul hr

theorem along_tangent (inputs : Nat) (c : Code) (f : Nat→ℝ→ℝ) (s : ℝ) (total k : Nat)
    (hc : Chronological c inputs total) (hf : ∀ i, DifferentiableAt ℝ (f i) s)
    (hi : inputs≤k) (hk : k < total) :
    let t:=along inputs c f total
    let n:=c.val[k-inputs]!
    deriv t[k]! s = localT n.op.val (t[n.left.val]! s) (t[n.right.val]! s)
      (deriv t[n.left.val]! s) (deriv t[n.right.val]! s) := by
  dsimp only
  rw [along_coord inputs c f total k hk hc,ite_eq_right (by omega)]
  dsimp only
  have hb := hc k hi hk
  have hl := (along_differentiable inputs c f s hf total hc _ (Nat.lt_trans hb.1 hk)).hasDerivAt
  have hr := (along_differentiable inputs c f s hf total hc _ (Nat.lt_trans hb.2 hk)).hasDerivAt
  unfold realNode localT
  split
  · exact (hl.add hr).deriv
  · split
    · exact (hl.sub hr).deriv
    · exact (hl.mul hr).deriv

theorem prefix_chronological (x : Words) (c : Code) (k : Nat) (t : List Pair)
    (hp : forwardPrefix x c k (some t)) : Chronological c x.length k := by
  induction k generalizing t with
  | zero => intro j h1 h2; omega
  | succ k ih =>
    obtain ⟨o,ho,h⟩ := hp
    cases o with
    | none => contradiction
    | some old =>
      obtain ⟨p,hp',he⟩ := h
      cases p with
      | none => contradiction
      | some z =>
        intro j h1 h2
        by_cases hj : j < k
        · exact ih old ho j h1 hj
        · have e : j=k := by omega
          subst j
          unfold nextPolicy at hp'
          rw [ite_eq_right (by omega)] at hp'
          split at hp'
          next hb => exact hb
          next => contradiction

/-- Classical partial of the independent real graph objective, at the base
    input vector along its original direction. No derivative recurrence occurs
    in this definition: `deriv` differentiates the whole composed expression. -/
noncomputable def partialCurve (x : Words) (c : Code) (j : Nat) (s : ℝ) : ℝ :=
  deriv ((along x.length c (fun i u => inputCurve x.val[i]! s + if i=j then u else 0) (size x c))[size x c-1]!) 0

theorem adjoint_partial (x : Words) (c : Code) (j : Nat) (s : ℝ)
    (hj : j < x.length) (hv : valid x c) (hc : Chronological c x.length (size x c)) :
    (reverseCurves (curvePrefix x c (size x c)) c x.length c.length)[j]! s = partialCurve x c j s := by
  let f : Nat→ℝ→ℝ := fun i u => inputCurve x.val[i]! s+if i=j then u else 0
  let g : Nat→ℝ→ℝ := fun i => inputCurve x.val[i]!
  let t:=curvePrefix x c (size x c)
  let b:=along x.length c f (size x c)
  let d : Nat→ℝ := fun i => deriv b[i]! 0
  have ht : t.length=size x c := curve_length x c _
  have hb : ∀ i, i < size x c → b[i]! 0=t[i]! s := by
    intro i hi
    change (along x.length c f (size x c))[i]! 0=(curvePrefix x c (size x c))[i]! s
    rw [←along_base x c]
    exact along_agree x.length c f g 0 s (by intro i; by_cases h : i=j <;> simp [f,g,h]) _ hc i hi
  have hf : ∀ i, DifferentiableAt ℝ (f i) 0 := by
    intro i; dsimp only [f]; split
    · fun_prop
    · fun_prop
  have hd : ∀ k, x.length≤k → k < t.length → let n:=c.val[k-x.length]!;
        d k=localT n.op.val (t[n.left.val]! s) (t[n.right.val]! s) (d n.left.val) (d n.right.val) := by
    intro k hi hk
    have hk' : k < size x c := by rw [←ht]; exact hk
    have h := along_tangent x.length c f 0 (size x c) k hc hf hi hk'
    have hn := hc k hi hk'
    dsimp only at h hn ⊢
    change d k=localT _ _ _ _ _ at h
    rw [hb _ (by omega),hb _ (by omega)] at h
    exact h
  have hbase : ∀ i < x.length, d i=if i=j then 1 else 0 := by
    intro i hi
    have hi' : i < size x c := by unfold size; omega
    change deriv ((along x.length c f (size x c))[i]!) 0 = _
    rw [along_coord x.length c f (size x c) i hi' hc,ite_eq_left hi]
    by_cases he : i=j
    · simp [f,he]
    · simp [f,he]
  have h := reverse_pairing t c x.length c.length d s (by rw [ht]; exact hv.1) (by rw [ht]) (by omega) (by rw [ht]; exact hc) hd
  have hsub : t.length-c.length=x.length := by rw [ht]; unfold size; omega
  rw [hsub,basis_pairing _ _ _ _ _ hj hbase,ht] at h
  exact h

/-- Classical first and directional second derivatives of every initial input
    coordinate, including shared operands and any admitted polynomial topology. -/
theorem ad_classical_post (x : Words) (c : Code) (t a : Tape) (hp : adPolicy x c (some (t,a))) :
    ∀ j < x.length, CurveMatches a.val[j]! (partialCurve x c j) := by
  have hpost := ad_policy_value x c _ hp t a rfl
  obtain ⟨o,ho,h⟩ := hp
  cases o with
  | none => contradiction
  | some ft =>
    have hc : Chronological c x.length (size x c) := by
      unfold forwardPolicy at ho
      split at ho
      · exact prefix_chronological x c _ _ ho
      · contradiction
    intro j hj
    have hbound : j < a.val.length := by have hl : a.val.length=size x c := hpost.2.2.1.trans hpost.2.1; unfold size at hl; omega
    have hm := hpost.2.2.2.2.2 j hbound
    have he : (reverseCurves (curvePrefix x c (size x c)) c x.length c.length)[j]! = partialCurve x c j := by
      funext s
      exact adjoint_partial x c j s hj hpost.1 hc
    rwa [he] at hm

def classicalPost (x : Words) (c : Code) (r : Option (Tape×Tape)) : Prop :=
  adPost x c r ∧ ∀ t a, r=some (t,a) → ∀ j < x.length, CurveMatches a.val[j]! (partialCurve x c j)

theorem classical_complete (x : Words) (c : Code) :
    CompletePolicyRefinement (exact_ssa_ad x c) (adPolicy x c) (classicalPost x c) := by
  apply complete_policy_refinement _ (ad_functional x c)
  apply WP.spec_mono (ad_policy x c)
  intro r hr
  refine ⟨hr,ad_policy_value x c r hr,?_⟩
  intro t a he; subst r
  exact ad_classical_post x c t a hr

end AxiomADResearch.NativeExactSsaClassicalProof
