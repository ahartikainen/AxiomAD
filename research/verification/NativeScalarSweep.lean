import NativeScalarDAG

/-! Register-level forward/reverse compiler. Local symbolic expressions refer
only to already allocated registers. One recursive call per tape row produces
both reverse sweeps; no whole-graph expression trees are constructed. -/
namespace AxiomADResearch.NativeScalarSweep
open NativeScalarGraphCompiler NativeScalarGraphSymbolic NativeScalarGraphReal NativeScalarDAG

abbrev REnv (n : Nat) := Fin n → Nat

def interpretRegs (v : Nat → ℝ) (r : REnv n) : Env n := fun i => v (r i)
def bounded (s : Nat) (r : REnv n) : Prop := ∀ i, r i < s

theorem bounded_mono (r : REnv n) (s t : Nat) (h : bounded s r) (ht : s ≤ t) : bounded t r :=
  fun i => Nat.lt_of_lt_of_le (h i) ht

theorem bounded_append (r : REnv n) (q : REnv m) (s : Nat) :
    bounded s (Fin.append r q) ↔ bounded s r ∧ bounded s q := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd m i),fun j => by simpa using h (Fin.natAdd n j)⟩
  · rintro ⟨hr,hq⟩ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hr j
    · simpa using hq j

theorem bounded_snoc (r : REnv n) (q s : Nat) : bounded s (Fin.snoc r q) ↔ bounded s r ∧ q < s := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h i.castSucc,by simpa using h (Fin.last n)⟩
  · rintro ⟨hr,hq⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hq
    · simpa using hr j

@[simp] theorem interpretRegs_append (v : Nat → ℝ) (r : REnv n) (q : REnv m) :
    interpretRegs v (Fin.append r q) = Fin.append (interpretRegs v r) (interpretRegs v q) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [interpretRegs]

@[simp] theorem interpretRegs_snoc (v : Nat → ℝ) (r : REnv n) (q : Nat) :
    interpretRegs v (Fin.snoc r q) = Fin.snoc (interpretRegs v r) (v q) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [interpretRegs]

@[simp] theorem interpret_append (x : Env n) (r : SEnv n k) (q : SEnv n m) :
    interpret x (Fin.append r q) = Fin.append (interpret x r) (interpret x q) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [interpret]

/-- Compile a finite output environment, without using a default output index
on any in-bounds entry. The length theorem is separate from semantic soundness. -/
def lowerEnv (es : SEnv n m) (refs : REnv n) (base : Nat) (rs : Code) : Code × REnv m :=
  let r := lowerMappedMany (List.ofFn es) refs base rs
  (r.1,fun i => r.2[i.val]!)

theorem lowerMappedMany_length (es : List (Expr n)) (refs : REnv n) (base : Nat) (rs : Code) :
    (lowerMappedMany es refs base rs).2.length = es.length := by
  induction es generalizing rs with
  | nil => rfl
  | cons e es ih => simp [lowerMappedMany,ih]

theorem lowerEnv_prefix (es : SEnv n m) (refs : REnv n) (base : Nat) (rs : Code) :
    rs <+: (lowerEnv es refs base rs).1 := lowerMappedMany_prefix _ _ _ _

theorem lowerEnv_layout (es : SEnv n m) (refs : REnv n) (base : Nat) (rs : Code)
    (hb : 3 ≤ base) (href : bounded (base+rs.length) refs) (hl : allRows rowLayout base rs) :
    allRows rowLayout base (lowerEnv es refs base rs).1 ∧
      bounded (base+(lowerEnv es refs base rs).1.length) (lowerEnv es refs base rs).2 := by
  have h := lowerMappedMany_layout (List.ofFn es) refs base rs hb href hl
  refine ⟨h.1,?_⟩
  intro i
  have hi : i.val < (lowerMappedMany (List.ofFn es) refs base rs).2.length := by rw [lowerMappedMany_length]; simp
  change (lowerMappedMany (List.ofFn es) refs base rs).2[i.val]! < _
  rw [getElem!_pos (lowerMappedMany (List.ofFn es) refs base rs).2 i.val hi]
  exact h.2 _ (List.getElem_mem hi)

theorem lowerEnv_sound (es : SEnv n m) (refs : REnv n) (base : Nat) (rs : Code) (v : Nat → ℝ)
    (hz : ∀ c : Fin 3, v (base-3+c.val) = (c.val : ℝ))
    (hm : allRows (rowMeaning v) base (lowerEnv es refs base rs).1) :
    interpretRegs v (lowerEnv es refs base rs).2 = interpret (interpretRegs v refs) es := by
  have h := lowerMappedMany_sound (List.ofFn es) refs base rs v hz hm
  funext i
  have hi : i.val < (lowerMappedMany (List.ofFn es) refs base rs).2.length := by rw [lowerMappedMany_length]; simp
  have hget := congrArg (fun l : List ℝ => l[i.val]!) h
  rw [getElem!_pos _ _ (by simpa using hi),getElem!_pos _ _ (by simp)] at hget
  change v (lowerMappedMany (List.ofFn es) refs base rs).2[i.val]! = denote (interpretRegs v refs) (es i)
  rw [getElem!_pos (lowerMappedMany (List.ofFn es) refs base rs).2 i.val hi]
  change v _ = denote (fun j => v (refs j)) (es i)
  simpa only [List.getElem_map,List.getElem_ofFn,Fin.eta] using hget

/-- Forward local program. Both inputs are register environments. -/
def forwardExpr (r : Row n) : SEnv (n+n) 2 :=
  ![symValue r (inputExpr n),symTangent r (inputExpr n) (directionExpr n)]

theorem forwardExpr_sound (r : Row n) (x d : Env n) :
    interpret (Fin.append x d) (forwardExpr r) = ![value r x,tangent r x d] := by
  have hx : interpret (Fin.append x d) (inputExpr n) = x := by
    funext i
    exact Fin.append_left x d i
  have hd : interpret (Fin.append x d) (directionExpr n) = d := by
    funext i
    exact Fin.append_right x d i
  funext i
  fin_cases i
  · change denote (Fin.append x d) (symValue r (inputExpr n)) = value r x
    rw [sym_value_sound,hx]
  · change denote (Fin.append x d) (symTangent r (inputExpr n) (directionExpr n)) = tangent r x d
    rw [sym_tangent_sound,hx,hd]

/-- Reverse local program. Current primal, tangent, adjoint and mixed
adjoint registers are its only variables. Results are ordered gradient then
mixed gradient; repeated operand indices are handled by symPull's updates. -/
def revX (n : Nat) : SEnv ((n+n)+((n+1)+(n+1))) n := fun i => .input ((i.castAdd n).castAdd ((n+1)+(n+1)))
def revD (n : Nat) : SEnv ((n+n)+((n+1)+(n+1))) n := fun i => .input ((i.natAdd n).castAdd ((n+1)+(n+1)))
def revG (n : Nat) : SEnv ((n+n)+((n+1)+(n+1))) (n+1) := fun i => .input ((i.castAdd (n+1)).natAdd (n+n))
def revDG (n : Nat) : SEnv ((n+n)+((n+1)+(n+1))) (n+1) := fun i => .input ((i.natAdd (n+1)).natAdd (n+n))

def reverseExpr (r : Row n) : SEnv ((n+n)+((n+1)+(n+1))) (n+n) :=
  let x := revX n
  let d := revD n
  let g := revG n
  let dg := revDG n
  Fin.append (symPull r x (g (Fin.last n)) (symTail g))
    (symPullTangent r x d (g (Fin.last n)) (dg (Fin.last n)) (symTail dg))

theorem reverseExpr_sound (r : Row n) (x d : Env n) (g dg : Env (n+1)) :
    interpret (Fin.append (Fin.append x d) (Fin.append g dg)) (reverseExpr r) =
      Fin.append (pull r x (g (Fin.last n)) (tail g))
        (pullTangent r x d (g (Fin.last n)) (dg (Fin.last n)) (tail dg)) := by
  let a := Fin.append (Fin.append x d) (Fin.append g dg)
  have hx : interpret a (revX n) = x := by funext i; simp [a,interpret,revX,denote]
  have hd : interpret a (revD n) = d := by
    funext i
    change a ((i.natAdd n).castAdd _) = d i
    exact (Fin.append_left _ _ _).trans (Fin.append_right _ _ _)
  have hg : interpret a (revG n) = g := by funext i; simp [a,interpret,revG,denote]
  have hdg : interpret a (revDG n) = dg := by
    funext i
    change a ((i.natAdd (n+1)).natAdd _) = dg i
    exact (Fin.append_right _ _ _).trans (Fin.append_right _ _ _)
  have hgl := congrFun hg (Fin.last n)
  have hdgl := congrFun hdg (Fin.last n)
  change denote a _ = _ at hgl hdgl
  change interpret a (reverseExpr r) = _
  simp only [reverseExpr,interpret_append,sym_pull_sound,sym_pull_tangent_sound,sym_tail_sound,hx,hd,hg,hdg,hgl,hdgl]

structure SweepRegs (n m : Nat) where
  primal : REnv m
  tangent : REnv m
  adjoint : REnv n
  mixed : REnv n

def SweepRegs.bounded (s : Nat) (r : SweepRegs n m) : Prop :=
  NativeScalarSweep.bounded s r.primal ∧ NativeScalarSweep.bounded s r.tangent ∧ NativeScalarSweep.bounded s r.adjoint ∧ NativeScalarSweep.bounded s r.mixed

def sweep (t : Tape n m) (base : Nat) (rs : Code) (x d : REnv n) (w dw : REnv m) : Code × SweepRegs n m :=
  match t with
  | .done => (rs,⟨x,d,w,dw⟩)
  | .step r rest =>
    let f := lowerEnv (forwardExpr r) (Fin.append x d) base rs
    let u := sweep rest base f.1 (Fin.snoc x (f.2 0)) (Fin.snoc d (f.2 1)) w dw
    let b := lowerEnv (reverseExpr r) (Fin.append (Fin.append x d) (Fin.append u.2.adjoint u.2.mixed)) base u.1
    (b.1,⟨u.2.primal,u.2.tangent,fun i => b.2 (i.castAdd _),fun i => b.2 (i.natAdd _)⟩)

theorem sweep_prefix (t : Tape n m) (base : Nat) (rs : Code) (x d : REnv n) (w dw : REnv m) :
    rs <+: (sweep t base rs x d w dw).1 := by
  induction t generalizing rs with
  | done => exact List.prefix_rfl
  | @step n m r rest ih =>
    simp only [sweep]
    exact (lowerEnv_prefix _ _ _ _).trans ((ih _ _ _ _ _).trans (lowerEnv_prefix _ _ _ _))

theorem sweep_layout (t : Tape n m) (base : Nat) (rs : Code) (x d : REnv n) (w dw : REnv m)
    (hb : 3 ≤ base) (hl : allRows rowLayout base rs)
    (hx : bounded (base+rs.length) x) (hd : bounded (base+rs.length) d)
    (hw : bounded (base+rs.length) w) (hdw : bounded (base+rs.length) dw) :
    allRows rowLayout base (sweep t base rs x d w dw).1 ∧
      (sweep t base rs x d w dw).2.bounded (base+(sweep t base rs x d w dw).1.length) := by
  induction t generalizing rs with
  | done => exact ⟨hl,hx,hd,hw,hdw⟩
  | @step n m r rest ih =>
    let f := lowerEnv (forwardExpr r) (Fin.append x d) base rs
    let x' : REnv (n+1) := Fin.snoc x (f.2 0)
    let d' : REnv (n+1) := Fin.snoc d (f.2 1)
    let u := sweep rest base f.1 x' d' w dw
    let refs := Fin.append (Fin.append x d) (Fin.append u.2.adjoint u.2.mixed)
    let b := lowerEnv (reverseExpr r) refs base u.1
    have hf := lowerEnv_layout (forwardExpr r) (Fin.append x d) base rs hb ((bounded_append x d _).mpr ⟨hx,hd⟩) hl
    have hpf : base+rs.length ≤ base+f.1.length := Nat.add_le_add_left (lowerEnv_prefix (forwardExpr r) (Fin.append x d) base rs).length_le _
    have hx' := (bounded_snoc x (f.2 0) _).mpr ⟨bounded_mono _ _ _ hx hpf,hf.2 0⟩
    have hd' := (bounded_snoc d (f.2 1) _).mpr ⟨bounded_mono _ _ _ hd hpf,hf.2 1⟩
    have hu := ih f.1 x' d' w dw hf.1 hx' hd' (bounded_mono _ _ _ hw hpf) (bounded_mono _ _ _ hdw hpf)
    have hpu : base+f.1.length ≤ base+u.1.length := Nat.add_le_add_left (sweep_prefix rest base f.1 x' d' w dw).length_le _
    have hxu := bounded_mono _ _ _ hx (hpf.trans hpu)
    have hdu := bounded_mono _ _ _ hd (hpf.trans hpu)
    have href : bounded (base+u.1.length) refs := (bounded_append _ _ _).mpr
      ⟨(bounded_append _ _ _).mpr ⟨hxu,hdu⟩,(bounded_append _ _ _).mpr ⟨hu.2.2.2.1,hu.2.2.2.2⟩⟩
    have hback := lowerEnv_layout (reverseExpr r) refs base u.1 hb href hu.1
    have hpb : base+u.1.length ≤ base+b.1.length := Nat.add_le_add_left (lowerEnv_prefix (reverseExpr r) refs base u.1).length_le _
    change allRows rowLayout base b.1 ∧ _
    exact ⟨hback.1,bounded_mono _ _ _ hu.2.1 hpb,bounded_mono _ _ _ hu.2.2.1 hpb,
      fun i => hback.2 (i.castAdd _),fun i => hback.2 (i.natAdd _)⟩

theorem sweep_sound (t : Tape n m) (base : Nat) (rs : Code) (x d : REnv n) (w dw : REnv m)
    (v : Nat → ℝ) (hz : ∀ c : Fin 3, v (base-3+c.val) = (c.val : ℝ))
    (hm : allRows (rowMeaning v) base (sweep t base rs x d w dw).1) :
    let p := (sweep t base rs x d w dw).2
    interpretRegs v p.primal = eval t (interpretRegs v x) ∧
    interpretRegs v p.tangent = forward t (interpretRegs v x) (interpretRegs v d) ∧
    interpretRegs v p.adjoint = reverse t (interpretRegs v x) (interpretRegs v w) ∧
    interpretRegs v p.mixed = reverseTangent t (interpretRegs v x) (interpretRegs v d) (interpretRegs v w) (interpretRegs v dw) := by
  induction t generalizing rs with
  | done => exact ⟨rfl,rfl,rfl,rfl⟩
  | @step n m r rest ih =>
    let f := lowerEnv (forwardExpr r) (Fin.append x d) base rs
    let x' : REnv (n+1) := Fin.snoc x (f.2 0)
    let d' : REnv (n+1) := Fin.snoc d (f.2 1)
    let u := sweep rest base f.1 x' d' w dw
    let refs := Fin.append (Fin.append x d) (Fin.append u.2.adjoint u.2.mixed)
    let b := lowerEnv (reverseExpr r) refs base u.1
    change allRows (rowMeaning v) base b.1 at hm
    have hmu : allRows (rowMeaning v) base u.1 := rows_prefix _ _ _ _ (lowerEnv_prefix _ _ _ _) hm
    have hmf : allRows (rowMeaning v) base f.1 := rows_prefix _ _ _ _ (sweep_prefix _ _ _ _ _ _ _) hmu
    have hf := lowerEnv_sound (forwardExpr r) (Fin.append x d) base rs v hz hmf
    rw [interpretRegs_append,forwardExpr_sound] at hf
    have h0 := congrFun hf 0
    have h1 := congrFun hf 1
    change v (f.2 0) = value r (interpretRegs v x) at h0
    change v (f.2 1) = tangent r (interpretRegs v x) (interpretRegs v d) at h1
    have hu := ih f.1 x' d' w dw hmu
    change interpretRegs v u.2.primal = _ ∧ interpretRegs v u.2.tangent = _ ∧
      interpretRegs v u.2.adjoint = _ ∧ interpretRegs v u.2.mixed = _ at hu
    have hx' : interpretRegs v x' = Fin.snoc (interpretRegs v x) (value r (interpretRegs v x)) := by
      simp [x',h0]
    have hd' : interpretRegs v d' = Fin.snoc (interpretRegs v d) (tangent r (interpretRegs v x) (interpretRegs v d)) := by
      simp [d',h1]
    rw [hx',hd'] at hu
    have hback := lowerEnv_sound (reverseExpr r) refs base u.1 v hz hm
    simp only [refs,interpretRegs_append,reverseExpr_sound] at hback
    simp only [sweep,eval,forward,reverse,reverseTangent]
    refine ⟨hu.1,hu.2.1,?_,?_⟩
    · funext i
      have h := congrFun hback (i.castAdd _)
      simp only [Fin.append_left] at h
      change v (b.2 (i.castAdd _)) = _ at h
      rw [hu.2.2.1] at h
      exact h
    · funext i
      have h := congrFun hback (i.natAdd _)
      simp only [Fin.append_right] at h
      change v (b.2 (i.natAdd _)) = _ at h
      rw [hu.2.2.1,hu.2.2.2] at h
      exact h

end AxiomADResearch.NativeScalarSweep
