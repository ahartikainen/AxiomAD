import NativeScalarSweepBudget

/-! Domain recovery: acceptance of the directly compiled program proves
that every graph primal is inside the differentiable real domain. These
strict domains persist on a neighborhood along any continuous curve. -/
namespace AxiomADResearch.NativeScalarSweepDomain
open NativeScalarGraphCompiler NativeScalarGraphSymbolic NativeScalarGraphReal NativeScalarDAG NativeScalarSweep NativeScalarSweepBudget
open NativeTraceBudget NativeTraceBinding NativeArithmeticTrace NativeSignedError
open Aeneas Aeneas.Std Result native_guards
open scoped Filter Topology

def rowDomain (v : Nat → ℝ) (_s : Nat) (r : CodeRow) : Prop := realDomain r.op (v r.a) (v r.b)

theorem intern_property (p : Nat → CodeRow → Prop) (base : Nat) (rs : Code) (r : CodeRow)
    (hp : allRows p base (intern base rs r).1) : p (intern base rs r).2 r := by
  unfold intern at hp ⊢
  cases hi : rs.findIdx? (fun x => decide (x = r)) with
  | some i =>
    simp only [hi] at hp ⊢
    obtain ⟨h,he,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    have he' : rs[i] = r := of_decide_eq_true he
    rw [← he']
    exact (allRows_index p base rs).mp hp i h
  | none =>
    simp only [hi] at hp ⊢
    exact ((allRows_append _ _ _ _).mp hp).2.1

theorem forward_domain (r : Row n) (x d : REnv n) (base : Nat) (rs : Code) (v : Nat → ℝ)
    (hd : allRows (rowDomain v) base (lowerEnv (forwardExpr r) (Fin.append x d) base rs).1) :
    realDomain r.op.val (interpretRegs v x r.a) (interpretRegs v x r.b) := by
  let es := forwardExpr r
  let refs := Fin.append x d
  let e := symValue r (inputExpr n)
  change allRows (rowDomain v) base (lowerMappedMany (List.ofFn es) refs base rs).1 at hd
  rw [List.ofFn_succ] at hd
  change allRows (rowDomain v) base (lowerMappedMany (e::List.ofFn (fun i => es i.succ)) refs base rs).1 at hd
  have hp := lowerMappedMany_prefix (List.ofFn (fun i : Fin 1 => es i.succ)) refs base (lowerMapped e refs base rs).1
  have h := rows_prefix (rowDomain v) base _ _ hp hd
  let row : CodeRow := ⟨r.op.val,x r.a,x r.b,x r.c⟩
  have he : lowerMapped e refs base rs = intern base rs row := by
    change intern base rs ⟨r.op.val,refs (r.a.castAdd n),refs (r.b.castAdd n),refs (r.c.castAdd n)⟩ = _
    simp [refs,row]
  rw [he] at h
  exact intern_property (rowDomain v) base rs row h

theorem sweep_domains (t : Tape n m) (base : Nat) (rs : Code) (x d : REnv n) (w dw : REnv m)
    (v : Nat → ℝ) (hz : ∀ c : Fin 3, v (base-3+c.val) = (c.val : ℝ))
    (hm : allRows (rowMeaning v) base (sweep t base rs x d w dw).1)
    (hd : allRows (rowDomain v) base (sweep t base rs x d w dw).1) :
    domains t (interpretRegs v x) := by
  induction t generalizing rs with
  | done => trivial
  | @step n m r rest ih =>
    let f := lowerEnv (forwardExpr r) (Fin.append x d) base rs
    let x' : REnv (n+1) := Fin.snoc x (f.2 0)
    let d' : REnv (n+1) := Fin.snoc d (f.2 1)
    let u := sweep rest base f.1 x' d' w dw
    let refs := Fin.append (Fin.append x d) (Fin.append u.2.adjoint u.2.mixed)
    have hp := lowerEnv_prefix (reverseExpr r) refs base u.1
    have hu := sweep_prefix rest base f.1 x' d' w dw
    have hmu := rows_prefix (rowMeaning v) base _ _ hp hm
    have hdu := rows_prefix (rowDomain v) base _ _ hp hd
    have hmf := rows_prefix (rowMeaning v) base _ _ hu hmu
    have hdf := rows_prefix (rowDomain v) base _ _ hu hdu
    have h := lowerEnv_sound (forwardExpr r) (Fin.append x d) base rs v hz hmf
    rw [interpretRegs_append,forwardExpr_sound] at h
    have h0 := congrFun h 0
    change v (f.2 0) = value r (interpretRegs v x) at h0
    have hx' : interpretRegs v x' = Fin.snoc (interpretRegs v x) (value r (interpretRegs v x)) := by simp [x',h0]
    have ht := ih f.1 x' d' w dw hmu hdu
    rw [hx'] at ht
    exact ⟨forward_domain r x d base rs v hdf,ht⟩

theorem compileSweep_domains (t : Tape k m) (output : Fin m) (x : Env (k+k)) (v : Nat → ℝ)
    (hp : prefixMeaning x v) (hm : allRows (rowMeaning v) (k+k+3) (compileSweep t output).1)
    (hd : allRows (rowDomain v) (k+k+3) (compileSweep t output).1) :
    domains t (interpret x (inputExpr k)) := by
  have hz : ∀ c : Fin 3, v (k+k+3-3+c.val) = (c.val : ℝ) := by simpa using hp.2
  have h := sweep_domains t (k+k+3) [] (inputRegs k) (directionRegs k)
    (unitRegs (k+k+3) output) (zeroRegs (k+k+3) m) v hz hm hd
  have hx : interpretRegs v (inputRegs k) = interpret x (inputExpr k) := by
    funext i; exact hp.1 ⟨i.val,by omega⟩
  rwa [hx] at h

local instance : Inhabited ArithmeticTraceRow := ⟨⟨0#u8,0#usize,0#usize,0#usize⟩⟩

theorem program_row_domains (expected : Words) (rows : Rows)
    (h : ∀ j < rows.length, realDomain rows.val[j]!.op.val
      (programExact expected rows rows.val[j]!.a.val) (programExact expected rows rows.val[j]!.b.val)) :
    allRows (rowDomain (programExact expected rows)) expected.length (codeRows rows) := by
  rw [allRows_index]
  intro j hj
  have hk : j < rows.val.length := by simpa [codeRows] using hj
  have he : (codeRows rows)[j] = codeRow rows.val[j]! := by simp [codeRows,getElem!_pos rows.val j hk]
  rw [he]
  exact h j hk

theorem sweep_bound_domains (t : Tape k m) (output : Fin m) (inputs directions expected : Words)
    (rows : Rows) (indices : Indices) (h : sweepBound t output inputs directions expected rows indices)
    (hd : ∀ j < rows.length, realDomain rows.val[j]!.op.val
      (programExact expected rows rows.val[j]!.a.val) (programExact expected rows rows.val[j]!.b.val)) :
    domains t (prefixEnv inputs k) := by
  obtain ⟨hp,hr,_⟩ := h
  have hlen := prefix_length k inputs directions expected hp
  have hl' : allRows rowLayout expected.length (codeRows rows) := by rw [hlen,hr]; exact (compileSweep_layout t output).1
  have hm := program_meaning expected rows hl'
  have hdom := program_row_domains expected rows hd
  rw [hlen,hr] at hm hdom
  have hx := prefix_meaning k inputs directions expected rows hp
  have hc := compileSweep_domains t output (prefixEnv expected (k+k)) (programExact expected rows) hx hm hdom
  rwa [(prefix_inputs k inputs directions expected hp).1] at hc

theorem certifySweep_domains (t : Tape k m) (output : Fin m) (inputs directions expected : Words)
    (rows : Rows) (indices : Indices) (words actual : Words) :
    certifySweepBudget t output inputs directions expected rows indices words actual ⦃ r => ∀ rs, r = some rs →
      domains t (prefixEnv inputs k) ⦄ := by
  unfold certifySweepBudget
  split
  next h =>
    apply WP.spec_mono (certifyBoundBudget_program_spec expected rows indices words actual)
    intro r hr rs he
    exact sweep_bound_domains t output inputs directions expected rows indices h (hr rs he).2
  next _ => simp

/-- The strict nonzero/positive conditions are open along continuous curves. -/
theorem local_domain_neighborhood (op : Nat) (a b : ℝ → ℝ) (s : ℝ)
    (ha : ContinuousAt a s) (hb : ContinuousAt b s) (hd : realDomain op (a s) (b s)) :
    ∀ᶠ u in nhds s, realDomain op (a u) (b u) := by
  by_cases h2 : op = 2
  · filter_upwards [ha.eventually_ne (hd.1 h2)] with u h
    subst op
    simp [realDomain,h]
  by_cases h6 : op = 6
  · filter_upwards [hb.eventually_ne (hd.2.1 h6)] with u h
    subst op
    simp [realDomain,h]
  by_cases h7 : op = 7
  · have hh : ∀ᶠ u in nhds s, (0:ℝ) < a u := continuousAt_const.eventually_lt ha (hd.2.2 h7)
    filter_upwards [hh] with u h
    subst op
    simp [realDomain,h]
  exact Filter.Eventually.of_forall (fun u => by simp [realDomain,h2,h6,h7])

theorem local_value_continuous (op : Nat) (a b c : ℝ → ℝ) (s : ℝ)
    (ha : ContinuousAt a s) (hb : ContinuousAt b s) (hc : ContinuousAt c s)
    (hd : realDomain op (a s) (b s)) (ho : op ≤ 8) :
    ContinuousAt (fun u => realOp op (a u) (b u) (c u)) s := by
  interval_cases op
  · exact ha.neg
  · exact ha.mul ha
  · change ContinuousAt (fun u => 1 / a u) s
    exact continuousAt_const.div ha (hd.1 rfl)
  · exact ha.add hb
  · exact ha.sub hb
  · exact ha.mul hb
  · exact ha.div hb (hd.2.1 rfl)
  · exact ha.sqrt
  · exact (ha.mul hb).add hc

theorem domains_neighborhood (t : Tape n m) (x : ℝ → Env n) (s : ℝ)
    (hx : ∀ i, ContinuousAt (fun u => x u i) s) (hd : domains t (x s)) :
    ∀ᶠ u in nhds s, domains t (x u) := by
  induction t with
  | done => exact Filter.Eventually.of_forall (fun _ => trivial)
  | @step n m r rest ih =>
    obtain ⟨h0,h1⟩ := hd
    let y : ℝ → Env (n+1) := fun u => Fin.snoc (x u) (value r (x u))
    have hy : ∀ i, ContinuousAt (fun u => y u i) s := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [y,value] using local_value_continuous r.op.val (fun u => x u r.a) (fun u => x u r.b)
          (fun u => x u r.c) s (hx r.a) (hx r.b) (hx r.c) h0 (by omega)
      · simpa [y] using hx j
    have htail := ih y hy h1
    have hlocal := local_domain_neighborhood r.op.val (fun u => x u r.a) (fun u => x u r.b) s (hx r.a) (hx r.b) h0
    filter_upwards [hlocal,htail] with u h0 h1
    exact ⟨h0,h1⟩

theorem classical_hvp_at_domain (t : Tape n m) (x d : Env n) (output : Fin m) (j : Fin n)
    (hd : domains t x) : HasDerivAt (fun s : ℝ => classicalGradient t (fun k => x k+s*d k) output j)
      (hvp t x d output j) 0 := by
  apply classical_hvp t x d output j hd
  apply domains_neighborhood t (fun s : ℝ => fun k => x k+s*d k) 0
  · intro i
    exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  · simpa using hd

end AxiomADResearch.NativeScalarSweepDomain
