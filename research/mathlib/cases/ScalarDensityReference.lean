import DensityExpressionReference

namespace AxiomADResearch.ScalarDensityReference
open DensityExpressionReference BinaryRangeReduction GammaDerivativeCertificates

/-- Continuous coordinates are (observation, location or shape, scale or
    rate or second shape). Discrete distributions take one continuous logit
    or log-rate coordinate and a fixed observation encoded in the tag. -/
inductive Density where
  | cauchy | lognormal | logistic | gamma | beta
  | bernoulliLogit (label : Bool)
  | poissonLog (count : Nat)
  deriving Repr

def x : Expr := .var 0
def a : Expr := .var 1
def b : Expr := .var 2

def minus (u v : Expr) : Expr := .add u (.neg v)
def divide (u v : Expr) : Expr := .mul u (.inv v)

def formula : Density → Expr
  | .cauchy => minus (minus (.log b) (.log (.add (square b) (square (minus x a))))) (.log .pi)
  | .lognormal => minus (minus (minus (.neg (.log b)) (.log x))
      (divide (square (minus (.log x) a)) (.mul (.rat 2) (square b))))
      (divide (.log (.mul (.rat 2) .pi)) (.rat 2))
  | .logistic =>
    let z := divide (minus x a) b
    minus (minus (.neg (.log b)) z) (.mul (.rat 2) (.log (.add (.rat 1) (.exp (.neg z)))))
  | .gamma => minus (.add (minus (.mul a (.log b)) (.lgamma a)) (.mul (minus a (.rat 1)) (.log x))) (.mul b x)
  | .beta => .add (.add (minus (minus (.lgamma (.add a b)) (.lgamma a)) (.lgamma b))
      (.mul (minus a (.rat 1)) (.log x))) (.mul (minus b (.rat 1)) (.log (minus (.rat 1) x)))
  | .bernoulliLogit label => .neg (.log (.add (.rat 1) (.exp (if label then .neg x else x))))
  | .poissonLog k => minus (minus (.mul (.rat k) x) (.exp x)) (.log (.rat k.factorial))

attribute [local simp] x a b minus divide square denote SupportsTwo DifferentiableExpr

/-- Standard normalized scalar densities (shape/rate for gamma). No dropped
    constants, propto convention, vector broadcasting, or boundary extension. -/
noncomputable def target (k : Density) (env : Nat → ℝ) : ℝ :=
  let y := env 0
  let m := env 1
  let s := env 2
  match k with
  | .cauchy => Real.log s - Real.log (s*s+(y-m)*(y-m)) - Real.log Real.pi
  | .lognormal => -Real.log s - Real.log y - (Real.log y-m)*(Real.log y-m)/(2*(s*s)) - Real.log (2*Real.pi)/2
  | .logistic => -Real.log s - (y-m)/s - 2*Real.log (1+Real.exp (-( (y-m)/s)))
  | .gamma => m*Real.log s-lgamma m+(m-1)*Real.log y-s*y
  | .beta => lgamma (m+s)-lgamma m-lgamma s+(m-1)*Real.log y+(s-1)*Real.log (1-y)
  | .bernoulliLogit label => -Real.log (1+Real.exp (if label then -y else y))
  | .poissonLog k => (k:ℝ)*y-Real.exp y-Real.log (k.factorial:ℝ)

def support (k : Density) (env : Nat → ℝ) : Prop :=
  match k with
  | .cauchy | .logistic => 0 < env 2
  | .lognormal => 0 < env 2 ∧ 0 < env 0
  | .gamma => 0 < env 1 ∧ 0 < env 2 ∧ 0 < env 0
  | .beta => 0 < env 1 ∧ 0 < env 2 ∧ 0 < env 0 ∧ env 0 < 1
  | .bernoulliLogit _ | .poissonLog _ => True

def supportQ (k : Density) (env : Nat → ℚ) : Bool :=
  match k with
  | .cauchy | .logistic => decide (0 < env 2)
  | .lognormal => decide (0 < env 2 ∧ 0 < env 0)
  | .gamma => decide (0 < env 1 ∧ 0 < env 2 ∧ 0 < env 0)
  | .beta => decide (0 < env 1 ∧ 0 < env 2 ∧ 0 < env 0 ∧ env 0 < 1)
  | .bernoulliLogit _ | .poissonLog _ => true

theorem support_sound (k : Density) (env : Nat → ℚ) (h : supportQ k env = true) :
    support k (fun i => (env i : ℝ)) := by
  cases k <;> simp [supportQ,support] at h ⊢
  all_goals try exact h
  exact ⟨h.1,h.2.1,h.2.2.1,by exact_mod_cast h.2.2.2⟩

theorem formula_sound (k : Density) (env : Nat → ℝ) : denote env (formula k) = target k env := by
  cases k with
  | bernoulliLogit label => cases label <;> simp [formula,target]
  | lognormal => simp [formula,target,sub_eq_add_neg,div_eq_mul_inv]
  | _ => simp [formula,target] ; rfl

theorem formula_two (k : Density) : SupportsTwo (formula k) := by
  cases k with
  | bernoulliLogit label => cases label <;> simp [formula]
  | _ => simp [formula]

theorem formula_valid (k : Density) (env : Nat → ℝ) (h : support k env) :
    DifferentiableExpr env (formula k) := by
  cases k with
  | bernoulliLogit label =>
    cases label <;> simp [formula] <;> positivity
  | cauchy =>
    simp [support] at h
    simp [formula]
    exact ⟨⟨h,add_pos_of_pos_of_nonneg (mul_pos h h) (mul_self_nonneg _)⟩,Real.pi_pos⟩
  | lognormal =>
    simp [support] at h
    simp [formula]
    exact ⟨⟨h,⟨h.2,h.1.ne'⟩⟩,Real.pi_pos⟩
  | logistic =>
    simp [support] at h
    simp [formula]
    exact ⟨⟨h,h.ne'⟩,h.ne',by positivity⟩
  | gamma =>
    simp [support] at h
    simp [formula]
    tauto
  | beta =>
    simp [support] at h
    simp [formula]
    have hp := add_pos h.1 h.2.1
    have hb : 0 < 1 - env 0 := by linarith [h.2.2.2]
    tauto
  | poissonLog k =>
    simp [formula]
    exact_mod_cast Nat.factorial_pos k

/-- Domain checks precede any enclosure computation. -/
def reference (k : Density) (env d v : Nat → ℚ) (p : Budget) : Option JetBounds :=
  if supportQ k env then referenceJet env d v p (formula k) else none

theorem reference_sound (k : Density) (env d v : Nat → ℚ) (p : Budget) (j : JetBounds)
    (h : reference k env d v p = some j) :
    support k (fun i => (env i : ℝ)) ∧
    j.value.encloses (target k (fun i => (env i : ℝ))) ∧
    j.first.encloses (denote (fun i => (env i : ℝ)) (diff d (formula k))) ∧
    j.mixed.encloses (denote (fun i => (env i : ℝ)) (diff v (diff d (formula k)))) := by
  unfold reference at h
  split at h
  next hs =>
    obtain ⟨hv,hd,hm⟩ := reference_jet_sound _ _ _ _ _ _ h
    exact ⟨support_sound _ _ hs,formula_sound k _ ▸ hv,hd,hm⟩
  next _ => contradiction

/-- Genuine derivatives along arbitrary curves with supplied tangent; the
    mixed derivative is of the first directional score with fixed seed. -/
theorem density_first (k : Density) (env : ℝ → Nat → ℝ) (d : Nat → ℚ) (t : ℝ)
    (hvar : ∀ i, HasDerivAt (fun z => env z i) (d i : ℝ) t)
    (h : support k (env t)) :
    HasDerivAt (fun z => target k (env z)) (denote (env t) (diff d (formula k))) t := by
  simpa only [formula_sound] using diff_sound env d t (formula k) hvar (formula_valid k _ h)

theorem density_mixed (k : Density) (env : ℝ → Nat → ℝ) (d v : Nat → ℚ) (t : ℝ)
    (hvar : ∀ i, HasDerivAt (fun z => env z i) (v i : ℝ) t)
    (h : support k (env t)) :
    HasDerivAt (fun z => denote (env z) (diff d (formula k)))
      (denote (env t) (diff v (diff d (formula k)))) t :=
  mixed_diff_sound _ _ _ _ _ hvar (formula_valid k _ h) (formula_two k)

/-- Independently check a proposed value, score and mixed derivative. The
    accepted tolerance is absolute and expressed in exact rational units. -/
def accept (k : Density) (env d v : Nat → ℚ) (p : Budget)
    (value first mixed tol : ℚ) : Bool :=
  match reference k env d v p with
  | none => false
  | some j => j.value.accept value tol && j.first.accept first tol && j.mixed.accept mixed tol

theorem accept_sound (k : Density) (env d v : Nat → ℚ) (p : Budget) (value first mixed tol : ℚ)
    (h : accept k env d v p value first mixed tol = true) :
    support k (fun i => (env i : ℝ)) ∧
    |(value : ℝ) - target k (fun i => (env i : ℝ))| ≤ (tol : ℝ) ∧
    |(first : ℝ) - denote (fun i => (env i : ℝ)) (diff d (formula k))| ≤ (tol : ℝ) ∧
    |(mixed : ℝ) - denote (fun i => (env i : ℝ)) (diff v (diff d (formula k)))| ≤ (tol : ℝ) := by
  unfold accept at h
  cases hj : reference k env d v p <;> simp [hj,Bool.and_eq_true] at h
  next j =>
    obtain ⟨hs,hv,hf,hm⟩ := reference_sound _ _ _ _ _ _ hj
    exact ⟨hs,Bounds.accept_sound _ _ _ _ hv h.1.1,
      Bounds.accept_sound _ _ _ _ hf h.1.2,Bounds.accept_sound _ _ _ _ hm h.2⟩

/-- Small independent analytic/numerical fixtures. Expected decimals are
    deliberately given as exact rationals with conservative tolerances.
    `#eval` executes the same reference used by the acceptance theorem. -/
def coordinates (y m s : ℚ) (i : Nat) : ℚ :=
  match i with | 0 => y | 1 => m | 2 => s | _ => 0

def basis (i j : Nat) : ℚ := if i = j then 1 else 0

def fixture (name : String) (k : Density) (y m s : ℚ) (i j : Nat)
    (value first mixed tolerance : ℚ) : IO Unit := do
  let env := coordinates y m s
  let p : Budget := ⟨16,64⟩
  match reference k env (basis i) (basis j) p with
  | none => throw (IO.userError (name ++ ": valid fixture rejected"))
  | some q =>
    if !(q.value.accept value tolerance && q.first.accept first tolerance &&
      q.mixed.accept mixed tolerance) then
      throw (IO.userError (name ++ ": enclosure does not certify fixture"))
    if q.value.accept (value+10) tolerance then
      throw (IO.userError (name ++ ": accepted deliberately incorrect value"))
    IO.println ("PASS " ++ name)

def fixtures : IO Unit := do
  fixture "cauchy" .cauchy 0 0 1 0 0 (-11447299/10000000) 0 (-2) (1/100000)
  fixture "lognormal" .lognormal 1 0 1 0 0 (-9189385/10000000) (-1) 0 (1/100000)
  fixture "logistic" .logistic 0 0 1 0 0 (-13862944/10000000) 0 (-1/2) (1/100000)
  fixture "bernoulli-logit true" (.bernoulliLogit true) 0 0 0 0 0 (-6931472/10000000) (1/2) (-1/4) (1/100000)
  fixture "bernoulli-logit false" (.bernoulliLogit false) 0 0 0 0 0 (-6931472/10000000) (-1/2) (-1/4) (1/100000)
  fixture "poisson-log" (.poissonLog 2) 0 0 0 0 0 (-16931472/10000000) 1 (-1) (1/100000)
  fixture "gamma active shape" .gamma 1 2 1 1 1 (-1) (-4227843/10000000) (-6449341/10000000) (1/20)
  fixture "beta active shape" .beta (1/2) 2 2 1 1 (4054651/10000000) (1401862/10000000) (-13/36) (1/10)
  for k in [Density.cauchy,Density.lognormal,Density.logistic,Density.gamma,Density.beta] do
    if (reference k (coordinates 0 0 0) (basis 0) (basis 0) ⟨16,64⟩).isSome then
      throw (IO.userError "invalid continuous domain admitted")
  IO.println "PASS invalid continuous domains"

#eval fixtures

end AxiomADResearch.ScalarDensityReference
