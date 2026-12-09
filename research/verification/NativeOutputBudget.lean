import NativeShapedTape

/-! A posteriori error certification of observed words from another evaluator.
The reference program is independently generated; the observed output need
not have the same rounding schedule. No claim about its caller is implicit. -/
namespace AxiomADResearch.NativeOutputBudget
open NativeShapedTape NativeScalarSweepBudget NativeScalarSweepDomain NativeScalarGraphCompiler NativeScalarGraphReal NativeArithmeticTrace NativeExecutableBudget NativeSignedError NativeTraceBinding
open Aeneas Aeneas.Std Result native_guards

def observedRadius (observed reference : U64) (radius : ℚ) : ℚ :=
  |wordRat observed.val - wordRat reference.val| + radius

def compareWord (observed reference : U64) (radius tolerance : ℚ) : Option ℚ :=
  if observed.val / 4503599627370496 % 2048 ≠ 2047 ∧
      reference.val / 4503599627370496 % 2048 ≠ 2047 ∧ 0 ≤ radius ∧ observedRadius observed reference radius ≤ tolerance then
    some (observedRadius observed reference radius)
  else none

theorem observedRadius_sound (observed reference : U64) (radius : ℚ) (target : ℝ)
    (h : |wordReal reference.val - target| ≤ (radius : ℝ)) :
    |wordReal observed.val - target| ≤ (observedRadius observed reference radius : ℝ) := by
  have ht := abs_sub_le (wordReal observed.val) (wordReal reference.val) target
  have hc : (observedRadius observed reference radius : ℝ) = |wordReal observed.val-wordReal reference.val| + (radius : ℝ) := by
    unfold observedRadius
    push_cast
    rw [wordRat_cast,wordRat_cast]
  rw [hc]
  linarith

theorem compareWord_sound (observed reference : U64) (radius tolerance result : ℚ) (target : ℝ)
    (h : compareWord observed reference radius tolerance = some result)
    (hr : |wordReal reference.val-target| ≤ (radius : ℝ)) :
    finite observed ∧ finite reference ∧ |wordReal observed.val-target| ≤ (result : ℝ) ∧ result ≤ tolerance := by
  unfold compareWord at h
  split at h
  next hc =>
    have he := Option.some.inj h
    subst result
    exact ⟨hc.1,hc.2.1,observedRadius_sound _ _ _ _ hr,hc.2.2.2⟩
  next _ => contradiction

/-- The selected coordinate is an independent verifier input, not a candidate
output index. Require the candidate reference trace to pass the entire sweep
gate first, then compare the observed word with that coordinate's radius. -/
def certifyObserved (t : Tape k m) (output : Fin m) (inputs directions expected : Words)
    (rows : Rows) (indices : Indices) (words actual : Words) (j : Nat) (observed : U64) (tolerance : ℚ) : Result (Option ℚ) := do
  let rs ← certifySweepBudget t output inputs directions expected rows indices words actual
  match rs with
  | none => ok none
  | some rs =>
    if j < indices.length then compareWord observed actual.val[j]! rs[indices.val[j]!.val]! tolerance |> ok
    else ok none

theorem certifyObserved_spec (t : Tape k m) (output : Fin m) (inputs directions expected : Words)
    (rows : Rows) (indices : Indices) (words actual : Words) (j : Nat) (observed : U64) (tolerance : ℚ) :
    certifyObserved t output inputs directions expected rows indices words actual j observed tolerance ⦃ r => ∀ radius, r = some radius →
      j < indices.length ∧ finite observed ∧
      |wordReal observed.val-(targets t output (prefixEnv inputs k) (prefixEnv directions k))[j]!| ≤ (radius : ℝ) ∧ radius ≤ tolerance ⦄ := by
  unfold certifyObserved
  apply WP.spec_bind (certifySweepBudget_spec t output inputs directions expected rows indices words actual)
  intro r hr
  cases r with
  | none => simp
  | some rs =>
    dsimp only
    split
    next hj =>
      simp only [WP.spec_ok]
      intro radius h
      have hh := compareWord_sound _ _ _ _ _ _ h (hr rs rfl j hj)
      exact ⟨hj,hh.1,hh.2.2.1,hh.2.2.2⟩
    next _ => simp

/-- The extra constant lanes in the normalized tape are independently fixed.
All real input and direction coordinates are decoded from the requested words. -/
def fixedPrefix (k : Nat) (inputs directions : Words) : Prop :=
  inputs.length = k+3 ∧ directions.length = k+3 ∧
  ∀ c : Fin 3, inputs.val[k+c.val]! = constantWord c ∧ directions.val[k+c.val]! = constantWord 0

instance (k : Nat) (inputs directions : Words) : Decidable (fixedPrefix k inputs directions) := by
  unfold fixedPrefix
  infer_instance

theorem fixedPrefix_sound (k : Nat) (inputs directions : Words) (h : fixedPrefix k inputs directions) :
    prefixEnv inputs (k+3) = extend (prefixEnv inputs k) ∧
    prefixEnv directions (k+3) = liftDirection (prefixEnv directions k) := by
  constructor <;> funext i <;> refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp [prefixEnv,extend]
  · simp [prefixEnv,extend,(h.2.2 l).1,constant_word_real]
  · simp [prefixEnv,liftDirection]
  · simp [prefixEnv,liftDirection,(h.2.2 l).2,constant_word_real]

inductive Coordinate (k : Nat) where
  | value
  | gradient (i : Fin k)
  | hvp (i : Fin k)

def Coordinate.index : Coordinate k → Nat
  | .value => 0
  | .gradient i => 2+i.val
  | .hvp i => 2+(k+3)+i.val

noncomputable def Coordinate.meaning (r : Request k) (x d : Env k) : Coordinate k → ℝ
  | .value => publicFunction r x
  | .gradient i => publicGradient r x i
  | .hvp i => deriv (fun s : ℝ => publicGradient r (fun j => x j+s*d j) i) 0

theorem coordinate_target (r : Request k) (t : Tape (k+3) m) (o : Fin m) (h : tapeMatches r t o)
    (x d : Env k) (hd : domains t (extend x)) (c : Coordinate k) :
    (targets t o (extend x) (liftDirection d))[c.index]! = c.meaning r x d := by
  cases c with
  | value => simp [Coordinate.index,Coordinate.meaning,targets,matched_function r t o h x]
  | gradient i =>
    rw [Coordinate.meaning,matched_gradient r t o h x i hd]
    have he : 2+i.val < ([eval t (extend x) o,forward t (extend x) (liftDirection d) o] ++
        List.ofFn (gradient t (extend x) o)).length := by simp; omega
    simp only [Coordinate.index,targets]
    rw [getElem!_pos _ _ (by simp; omega),List.getElem_append_left he]
    rw [List.getElem_append_right (by simp),List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp only [List.length_cons,List.length_nil,Fin.val_castAdd]
    omega
  | hvp i =>
    rw [Coordinate.meaning,(matched_hvp r t o h x d i hd).deriv]
    simp only [Coordinate.index,targets]
    rw [getElem!_pos _ _ (by simp; omega),List.getElem_append_right (by simp only [List.length_append,List.length_cons,List.length_nil,List.length_ofFn]; omega)]
    rw [List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_ofFn,Fin.val_castAdd]
    omega

/-- Final shaped-coordinate gate. It binds the independently requested shape
program, fixed constant lanes, requested scalar coordinate, and exact-real
error budget. It certifies the *observed word*, not the Rust control flow. -/
def certifyShapedObserved (r : Request k) (t : Tape (k+3) m) (o : Fin m)
    (inputs directions expected : Words) (rows : Rows) (indices : Indices) (words actual : Words)
    (c : Coordinate k) (observed : U64) (tolerance : ℚ) : Result (Option ℚ) :=
  if tapeMatches r t o ∧ fixedPrefix k inputs directions then
    certifyObserved t o inputs directions expected rows indices words actual c.index observed tolerance
  else ok none

theorem certifyShapedObserved_spec (r : Request k) (t : Tape (k+3) m) (o : Fin m)
    (inputs directions expected : Words) (rows : Rows) (indices : Indices) (words actual : Words)
    (c : Coordinate k) (observed : U64) (tolerance : ℚ) :
    certifyShapedObserved r t o inputs directions expected rows indices words actual c observed tolerance ⦃ result =>
      ∀ radius, result = some radius → finite observed ∧
      |wordReal observed.val-c.meaning r (prefixEnv inputs k) (prefixEnv directions k)| ≤ (radius : ℝ) ∧ radius ≤ tolerance ⦄ := by
  unfold certifyShapedObserved
  split
  next h =>
    unfold certifyObserved
    apply WP.spec_bind (WP.spec_and (certifySweepBudget_spec t o inputs directions expected rows indices words actual)
      (certifySweep_domains t o inputs directions expected rows indices words actual))
    intro result hr
    cases result with
    | none => simp
    | some rs =>
      dsimp only
      split
      next hj =>
        simp only [WP.spec_ok]
        intro radius he
        have hbound := hr.1 rs rfl c.index hj
        have hd := hr.2 rs rfl
        obtain ⟨hx,hy⟩ := fixedPrefix_sound k inputs directions h.2
        rw [hx] at hd
        rw [hx,hy,coordinate_target r t o h.1 _ _ hd c] at hbound
        have hh := compareWord_sound _ _ _ _ _ _ he hbound
        exact ⟨hh.1,hh.2.2.1,hh.2.2.2⟩
      next _ => simp
  next _ => simp

/-- A batch shares the single reference admission and propagates the same
per-coordinate guarantee to every observed result in the requested order. -/
def compareBatch (indices : Indices) (actual : Words) (rs : Array ℚ) (tol : ℚ) :
    List (Coordinate k) → List U64 → Option (List ℚ)
  | [],[] => some []
  | c::cs,w::ws => do
    if c.index < indices.length then
      let radius ← compareWord w actual.val[c.index]! rs[indices.val[c.index]!.val]! tol
      let rest ← compareBatch indices actual rs tol cs ws
      return radius::rest
    else none
  | _,_ => none

noncomputable def BatchPost (r : Request k) (x d : Env k) (tol : ℚ) :
    List (Coordinate k) → List U64 → List ℚ → Prop
  | [],[],[] => True
  | c::cs,w::ws,e::es => finite w ∧ |wordReal w.val-c.meaning r x d| ≤ (e : ℝ) ∧ e ≤ tol ∧ BatchPost r x d tol cs ws es
  | _,_,_ => False

theorem compareBatch_sound (r : Request k) (x d : Env k) (indices : Indices) (actual : Words) (rs : Array ℚ) (tol : ℚ)
    (hb : ∀ c : Coordinate k, c.index < indices.length →
      |wordReal actual.val[c.index]!.val-c.meaning r x d| ≤ (rs[indices.val[c.index]!.val]! : ℝ))
    (cs : List (Coordinate k)) (ws : List U64) (es : List ℚ)
    (h : compareBatch indices actual rs tol cs ws = some es) : BatchPost r x d tol cs ws es := by
  induction cs generalizing ws es with
  | nil =>
    cases ws <;> simp [compareBatch] at h
    subst es
    trivial
  | cons c cs ih =>
    cases ws with
    | nil => simp [compareBatch] at h
    | cons w ws =>
      simp only [compareBatch] at h
      by_cases hj : c.index < indices.length
      · simp only [ite_eq_left hj] at h
        cases he : compareWord w actual.val[c.index]! rs[indices.val[c.index]!.val]! tol with
        | none => rw [he] at h; contradiction
        | some e =>
          rw [he] at h
          change (do let rest ← compareBatch indices actual rs tol cs ws; some (e::rest)) = some es at h
          cases ht : compareBatch indices actual rs tol cs ws with
          | none => rw [ht] at h; contradiction
          | some tail =>
            rw [ht] at h
            have heq : some (e::tail) = some es := h
            have heq := Option.some.inj heq
            subst es
            have hh := compareWord_sound _ _ _ _ _ _ he (hb c hj)
            exact ⟨hh.1,hh.2.2.1,hh.2.2.2,ih ws tail ht⟩
      · simp [hj] at h

def certifyShapedBatch (r : Request k) (t : Tape (k+3) m) (o : Fin m)
    (inputs directions expected : Words) (rows : Rows) (indices : Indices) (words actual : Words)
    (cs : List (Coordinate k)) (observed : List U64) (tol : ℚ) : Result (Option (List ℚ)) := do
  if tapeMatches r t o ∧ fixedPrefix k inputs directions then
    let rs ← certifySweepBudget t o inputs directions expected rows indices words actual
    match rs with
    | none => ok none
    | some rs => ok (compareBatch indices actual rs tol cs observed)
  else ok none

theorem certifyShapedBatch_spec (r : Request k) (t : Tape (k+3) m) (o : Fin m)
    (inputs directions expected : Words) (rows : Rows) (indices : Indices) (words actual : Words)
    (cs : List (Coordinate k)) (observed : List U64) (tol : ℚ) :
    certifyShapedBatch r t o inputs directions expected rows indices words actual cs observed tol ⦃ result =>
      ∀ radii, result = some radii → BatchPost r (prefixEnv inputs k) (prefixEnv directions k) tol cs observed radii ⦄ := by
  unfold certifyShapedBatch
  split
  next h =>
    apply WP.spec_bind (WP.spec_and (certifySweepBudget_spec t o inputs directions expected rows indices words actual)
      (certifySweep_domains t o inputs directions expected rows indices words actual))
    intro result hr
    cases result with
    | none => simp
    | some rs =>
      dsimp only
      simp only [WP.spec_ok]
      intro radii he
      apply compareBatch_sound _ _ _ _ _ _ _ _ _ _ _ he
      intro c hj
      have hbound := hr.1 rs rfl c.index hj
      have hd := hr.2 rs rfl
      obtain ⟨hx,hy⟩ := fixedPrefix_sound k inputs directions h.2
      rw [hx] at hd
      rwa [hx,hy,coordinate_target r t o h.1 _ _ hd c] at hbound
  next _ => simp

end AxiomADResearch.NativeOutputBudget
