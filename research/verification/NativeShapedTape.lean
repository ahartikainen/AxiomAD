import NativeShapedNormalize

/-! Bind an independently specified shaped graph to a chronological scalar
SSA tape. Literal lanes are supplied as independent scalar prefix coordinates;
their directions are zero when differentiating the public input coordinates. -/
namespace AxiomADResearch.NativeShapedTape
open NativeShapedNormalize NativeScalarDAG NativeScalarGraphCompiler NativeScalarGraphSymbolic NativeScalarGraphReal NativeTraceBudget

def tapeCode : Tape n m → Code
  | .done => []
  | .step r rest => ⟨r.op.val,r.a.val,r.b.val,r.c.val⟩ :: tapeCode rest

theorem tapeCode_length (t : Tape n m) : n+(tapeCode t).length = m := by
  induction t with
  | done => simp [tapeCode]
  | step r rest ih => simp only [tapeCode,List.length_cons]; omega

noncomputable def valuation (t : Tape n m) (x : Env n) (i : Nat) : ℝ :=
  if h : i < m then eval t x ⟨i,h⟩ else 0

theorem valuation_prefix (t : Tape n m) (x : Env n) (i : Fin n) : valuation t x i.val = x i := by
  induction t with
  | done => simp [valuation,eval,i.isLt]
  | @step n m r rest ih =>
    change valuation rest (Fin.snoc x (value r x)) i.val = x i
    simpa using ih (Fin.snoc x (value r x)) i.castSucc

theorem valuation_rows (t : Tape n m) (x : Env n) : allRows (rowMeaning (valuation t x)) n (tapeCode t) := by
  induction t with
  | done => trivial
  | @step n m r rest ih =>
    change allRows (rowMeaning (valuation rest (Fin.snoc x (value r x)))) n (_ :: tapeCode rest)
    refine ⟨?_,ih _⟩
    simp only [rowMeaning]
    let y : Env (n+1) := Fin.snoc x (value r x)
    have h0 : valuation rest y n = value r x := by simpa [y] using valuation_prefix rest y (Fin.last n)
    have ha : valuation rest y r.a.val = x r.a := by simpa [y] using valuation_prefix rest y r.a.castSucc
    have hb : valuation rest y r.b.val = x r.b := by simpa [y] using valuation_prefix rest y r.b.castSucc
    have hc : valuation rest y r.c.val = x r.c := by simpa [y] using valuation_prefix rest y r.c.castSucc
    change valuation rest y n = _
    rw [h0]
    change value r x = realOp r.op.val (valuation rest y r.a.val) (valuation rest y r.b.val) (valuation rest y r.c.val)
    rw [ha,hb,hc]
    rfl

structure Request (k : Nat) where
  inputs : List (NativeShapedNormalize.Group (Fin k))
  literals : List (NativeShapedNormalize.Group (Fin k))
  ops : List Op
  output : Nat

def expression (r : Request k) : Option (Expr k) :=
  output (symbolicAlgebra k) (r.literals.map (NativeShapedNormalize.Group.map Expr.input)) r.ops (r.inputs.map (NativeShapedNormalize.Group.map Expr.input)) r.output

def normalizedCode (r : Request k) : Option (Code × Nat) :=
  (expression r).map (fun e => lowerMapped e Fin.val (k+3) [])

def tapeMatches (r : Request k) (t : Tape (k+3) m) (o : Fin m) : Prop :=
  normalizedCode r = some (tapeCode t,o.val)

instance (r : Request k) (t : Tape (k+3) m) (o : Fin m) : Decidable (tapeMatches r t o) := by
  unfold tapeMatches; infer_instance

noncomputable def publicValue (r : Request k) (x : Env k) : Option ℝ :=
  output realAlgebra (r.literals.map (NativeShapedNormalize.Group.map x)) r.ops (r.inputs.map (NativeShapedNormalize.Group.map x)) r.output

noncomputable def extend (x : Env k) : Env (k+3) := Fin.append x (fun c : Fin 3 => (c.val : ℝ))
noncomputable def liftDirection (d : Env k) : Env (k+3) := Fin.append d (fun _ : Fin 3 => 0)

/-- The gate compares both the independent scalar code and output index. -/
theorem matched_primal (r : Request k) (t : Tape (k+3) m) (o : Fin m) (h : tapeMatches r t o) (x : Env k) :
    publicValue r x = some (eval t (extend x) o) := by
  unfold tapeMatches normalizedCode at h
  cases he : expression r with
  | none => simp [he] at h
  | some e =>
    rw [he,Option.map_some,Option.some.injEq] at h
    have hv := valuation_rows t (extend x)
    have hc : (lowerMapped e Fin.val (k+3) []).1 = tapeCode t := congrArg Prod.fst h
    have ho : (lowerMapped e Fin.val (k+3) []).2 = o.val := congrArg Prod.snd h
    have hz : ∀ c : Fin 3, valuation t (extend x) (k+3-3+c.val) = (c.val : ℝ) := by
      intro c
      simpa [extend] using valuation_prefix t (extend x) (c.natAdd k)
    rw [← hc] at hv
    have hs := lowerMapped_sound e Fin.val (k+3) [] (valuation t (extend x)) hz hv
    rw [ho] at hs
    have henv : (fun i : Fin k => valuation t (extend x) i.val) = x := by
      funext i
      simpa [extend] using valuation_prefix t (extend x) (i.castAdd 3)
    rw [henv] at hs
    have hp := shaped_symbolic_sound x (r.literals.map (NativeShapedNormalize.Group.map Expr.input)) (r.inputs.map (NativeShapedNormalize.Group.map Expr.input)) r.ops r.output
    change Option.map (denote x) (expression r) = _ at hp
    rw [he] at hp
    simp only [Option.map_some,List.map_map,Function.comp_def,NativeShapedNormalize.Group.map] at hp
    have hv' : valuation t (extend x) o.val = eval t (extend x) o := by simp [valuation,o.isLt]
    rw [hv'] at hs
    unfold publicValue
    rw [hs]
    exact hp.symm

noncomputable def publicFunction (r : Request k) (x : Env k) : ℝ := (publicValue r x).getD 0

noncomputable def publicGradient (r : Request k) (x : Env k) (j : Fin k) : ℝ :=
  deriv (fun s : ℝ => publicFunction r (fun i => x i+s*unit j i)) 0

theorem extend_curve (x d : Env k) (s : ℝ) :
    extend (fun i => x i+s*d i) = fun j => extend x j+s*liftDirection d j := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [extend,liftDirection]

theorem lift_unit (j : Fin k) : liftDirection (unit j) = unit (j.castAdd 3) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp [liftDirection,unit]
  · have h : l.natAdd k ≠ j.castAdd 3 := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    simp [liftDirection,unit,h]

theorem matched_function (r : Request k) (t : Tape (k+3) m) (o : Fin m) (h : tapeMatches r t o) (x : Env k) :
    publicFunction r x = eval t (extend x) o := by simp [publicFunction,matched_primal r t o h x]

theorem matched_classical_gradient (r : Request k) (t : Tape (k+3) m) (o : Fin m) (h : tapeMatches r t o) (x : Env k) (j : Fin k) :
    publicGradient r x j = classicalGradient t (extend x) o (j.castAdd 3) := by
  unfold publicGradient classicalGradient
  congr 1
  funext s
  rw [matched_function r t o h,extend_curve,lift_unit]

theorem matched_gradient (r : Request k) (t : Tape (k+3) m) (o : Fin m) (h : tapeMatches r t o) (x : Env k) (j : Fin k)
    (hd : domains t (extend x)) : publicGradient r x j = gradient t (extend x) o (j.castAdd 3) := by
  rw [matched_classical_gradient r t o h,classical_gradient _ _ _ _ hd]

theorem matched_hvp (r : Request k) (t : Tape (k+3) m) (o : Fin m) (h : tapeMatches r t o) (x d : Env k) (j : Fin k)
    (hd : domains t (extend x)) :
    HasDerivAt (fun s : ℝ => publicGradient r (fun i => x i+s*d i) j)
      (hvp t (extend x) (liftDirection d) o (j.castAdd 3)) 0 := by
  have hh := NativeScalarSweepDomain.classical_hvp_at_domain t (extend x) (liftDirection d) o (j.castAdd 3) hd
  have he : (fun s : ℝ => publicGradient r (fun i => x i+s*d i) j) =
      (fun s : ℝ => classicalGradient t (fun i => extend x i+s*liftDirection d i) o (j.castAdd 3)) := by
    funext s
    rw [matched_classical_gradient r t o h,extend_curve]
  rw [he]
  exact hh

end AxiomADResearch.NativeShapedTape
