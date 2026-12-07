import UnifiedDAGCalculus
import UnifiedDAGSchedule
import UnifiedDAGReverse

namespace AxiomADResearch.UnifiedCompiler

open UnifiedDAG
open OperatorJet (Jet Curve vmap)
variable {K : Type} [Field K]

/-- The first integrated exact compiler API. The schedule and the unscheduled
reverse program share the prepared kernels. Only the compiler-produced
program is admitted to this API without additional proof obligations.
Proof fields are erased and no source matrix closure is needed at evaluation. -/
structure Executable (K : Type) [Field K] (Γ : List Nat) (n : Nat) where
  program : Prepared K Γ n
  schedule : UnifiedSchedule.PreparedSchedule K Γ n
  scheduleMatches : schedule = UnifiedSchedule.annotate program
  reverseValid : UnifiedReverse.Valid program

/-- Data is bound once. Changing fixed data requires preparing a new
executable. Active values and input vectors are supplied only at evaluation. -/
def compile [DecidableEq K] (budget ww sw : Nat) (d : Nat → K) (p : Source K Γ n) : Executable K Γ n :=
  let q := prepare budget ww sw d p
  ⟨q,UnifiedSchedule.annotate q,rfl,UnifiedReverse.prepared_valid budget ww sw d p⟩

private theorem schedule_value (c : Executable K Γ n) (x : Nat → K) (e : Env K Γ) :
    UnifiedSchedule.runPrimal c.schedule x e = some (UnifiedDAG.run c.program x e) := by
  rw [c.scheduleMatches, UnifiedSchedule.runPrimal, UnifiedSchedule.run_sound]
  rfl

private theorem schedule_jet (c : Executable K Γ n) (x : Nat → Jet K) (e : Env (Jet K) Γ) :
    UnifiedSchedule.runJet c.schedule x e = some (UnifiedDAG.runJet c.program x e) := by
  rw [c.scheduleMatches, UnifiedSchedule.runJet, UnifiedSchedule.run_sound]
  rfl

/-- The verified schedule cannot lose a required register. Total interface:
no default zero, panic or silent fallback is used if a slot is missing. -/
def value (c : Executable K Γ n) (x : Nat → K) (e : Env K Γ) : Vector K n :=
  (UnifiedSchedule.runPrimal c.schedule x e).get (by rw [schedule_value]; rfl)

def jet (c : Executable K Γ n) (x : Nat → Jet K) (e : Env (Jet K) Γ) : Vector (Jet K) n :=
  (UnifiedSchedule.runJet c.schedule x e).get (by rw [schedule_jet]; rfl)

def valueAndVjp (c : Executable K Γ n) (x : Nat → K) (e : Env K Γ) (w : Vector K n) : UnifiedReverse.Result K Γ n :=
  UnifiedReverse.run x c.program e w

theorem value_eq (c : Executable K Γ n) (x : Nat → K) (e : Env K Γ) :
    value c x e = UnifiedDAG.run c.program x e := Option.get_of_eq_some _ (schedule_value c x e)

theorem jet_eq (c : Executable K Γ n) (x : Nat → Jet K) (e : Env (Jet K) Γ) :
    jet c x e = UnifiedDAG.runJet c.program x e := Option.get_of_eq_some _ (schedule_jet c x e)

theorem compile_value [DecidableEq K] (budget ww sw : Nat) (d x : Nat → K)
    (p : Source K Γ n) (e : Env K Γ) :
    value (compile budget ww sw d p) x e = reference d x p e := by
  rw [value_eq]
  exact prepare_sound budget ww sw d x p e

theorem compile_jet [DecidableEq K] (budget ww sw : Nat) (d : Nat → K) (x : Nat → Jet K)
    (p : Source K Γ n) (e : Env (Jet K) Γ) :
    jet (compile budget ww sw d p) x e = referenceJet d x p e := by
  rw [jet_eq]
  exact prepare_jet_sound budget ww sw d x p e

theorem reverse_value (c : Executable K Γ n) (x : Nat → K) (e : Env K Γ) (w : Vector K n) :
    (valueAndVjp c x e w).output = value c x e := by
  rw [value_eq,valueAndVjp,UnifiedReverse.run_output]

theorem jet_value (c : Executable K Γ n) (x : Nat → Jet K) (e : Env (Jet K) Γ) :
    vmap Jet.value (jet c x e) = value c (fun i => (x i).value) (e.map Jet.value) := by
  rw [jet_eq,value_eq,run_jet_primal]

/-- The seeded reverse result is the adjoint of the compiled scheduled
first directional derivative, jointly in active parameters and inputs. -/
theorem reverse_duality (c : Executable K Γ n) (x : Nat → Jet K) (e : Env (Jet K) Γ) (w : Vector K n) :
    let b := valueAndVjp c (fun i => (x i).value) (e.map Jet.value) w
    UnifiedReverse.inner w (vmap Jet.first (jet c x e)) =
      UnifiedReverse.envPair b.inputs (e.map Jet.first) + MixedPullback.pair b.params (fun i => (x i).first) := by
  rw [jet_eq]
  exact UnifiedReverse.reverse_pairing c.program c.reverseValid x e w

/-- Classical first and second directional derivatives of the actual total
scheduled API, rather than a separate mathematical interpreter. -/
theorem classical_second [DecidableEq Real] (budget ww sw : Nat) (d : Nat → Real)
    (x : Nat → Curve) (hx : ∀ i, OperatorJet.Valid (x i)) (p : Source Real Γ n)
    (e : Env Curve Γ) (he : UnifiedCalculus.ValidEnv e) (j : Fin n) (t : Real) :
    let c := compile budget ww sw d p
    let f := fun s => (value c (fun i => (x i s).value) (e.map (fun v => (v s).value))).get j
    let q := (jet c (fun i => x i t) (e.map (fun v => v t))).get j
    HasDerivAt f q.first t ∧ HasDerivAt (deriv f) q.second t := by
  dsimp only
  simp only [value_eq,jet_eq,compile]
  exact UnifiedCalculus.classical_second budget ww sw d x hx p e he j t

set_option maxHeartbeats 1000000 in
/-- The actual seeded reverse sweep differentiates the mathematical weighted
output along any admissible joint parameter/input curve. -/
theorem classical_vjp [DecidableEq Real] (budget ww sw : Nat) (d : Nat → Real)
    (x : Nat → Curve) (hx : ∀ i, OperatorJet.Valid (x i)) (p : Source Real Γ n)
    (e : Env Curve Γ) (he : UnifiedCalculus.ValidEnv e) (w : Vector Real n) (t : Real) :
    let c := compile budget ww sw d p
    let et := e.map (fun v => v t)
    let b := valueAndVjp c (fun i => (x i t).value) (et.map Jet.value) w
    HasDerivAt (fun s => UnifiedReverse.inner w (value c (fun i => (x i s).value) (e.map (fun v => (v s).value))))
      (UnifiedReverse.envPair b.inputs (et.map Jet.first) +
        MixedPullback.pair b.params (fun i => (x i t).first)) t := by
  dsimp only
  let c := compile budget ww sw d p
  let et := e.map (fun v => v t)
  have hr := reverse_duality c (fun i => x i t) et w
  dsimp only at hr
  change HasDerivAt (fun s => UnifiedReverse.inner w (value c (fun i => (x i s).value) (e.map (fun v => (v s).value))))
    (UnifiedReverse.envPair (valueAndVjp c (fun i => (x i t).value) (et.map Jet.value) w).inputs (et.map Jet.first) +
      MixedPullback.pair (valueAndVjp c (fun i => (x i t).value) (et.map Jet.value) w).params (fun i => (x i t).first)) t
  rw [← hr]
  have h (i : Fin n) : HasDerivAt (fun s => w.get i * (value c (fun j => (x j s).value) (e.map (fun v => (v s).value))).get i)
      (w.get i * ((jet c (fun j => x j t) et).get i).first) t :=
    (classical_second budget ww sw d x hx p e he i t).1.const_mul _
  simpa only [UnifiedReverse.inner,dotProduct,OperatorJet.vmap_get] using
    (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i))

/-- Count actual live vector instructions, not scalar FLOPs or wall time. -/
def liveInstructions (c : Executable K Γ n) : Nat := UnifiedSchedule.executedCount c.schedule.2

theorem live_count_bound [DecidableEq K] (budget ww sw : Nat) (d : Nat → K) (p : Source K Γ n) :
    liveInstructions (compile budget ww sw d p) ≤ instructions p := by
  unfold liveInstructions compile
  exact (UnifiedSchedule.executed_count_le (prepare budget ww sw d p)).trans_eq (map_instruction_count _ p)

/-- Reproducible compiler regression cases with heterogeneous dimensions,
multiple input vectors and overlapping active parameter addresses. -/
def testProgram (m n k variant : Nat) : Source ℚ [n,k] k :=
  let a : Fin m → Fin n → Staging.Coeff ℚ := fun i j =>
    if (i.val+j.val+variant)%3 == 0 then .data (i.val+j.val)
    else if (i.val+variant)%2 == 0 then .lit 0
    else .mul (.active (j.val%3)) (.add (.active (i.val%3)) (.lit 2))
  let b : Fin k → Fin m → Staging.Coeff ℚ := fun i j =>
    if (i.val+j.val+variant)%2 == 0 then .lit ((i.val+1)*(j.val+2))
    else .neg (.active ((i.val+j.val)%3))
  -- The second matvec result is shared; the second original input is live.
  .bind (.apply a .here)
    (.bind (.apply b .here)
      (.bind (.add .here .here)
        (.bind (.add .here (.there (.there (.there (.there .here))))) (.output .here))))

private def equalJets {n : Nat} (a b : Vector (Jet ℚ) n) : Bool :=
  (List.finRange n).all fun i => (a.get i).value == (b.get i).value &&
    (a.get i).first == (b.get i).first && (a.get i).second == (b.get i).second

#eval do
  let mut count := 0
  let mut coordinateChecks := 0
  for (m,n,k) in [(3,2,4),(2,5,1),(4,4,4),(0,3,2),(3,0,2),(2,3,0),(0,0,0),(1,1,1)] do
    for variant in List.range 4 do
      let p := testProgram m n k variant
      let d : Nat → ℚ := fun i => i+1
      let c := compile 2 1 1 d p
      for point in List.range 4 do
        let t : Nat := point
        let x : Nat → Jet ℚ := fun i => ⟨(↑t : ℚ)-(↑i : ℚ), (i+1 : ℚ), (↑(t%2) : ℚ)⟩
        let v : Vector (Jet ℚ) n := Vector.ofFn fun i => ⟨(↑(i.val+t) : ℚ),1,2⟩
        let u : Vector (Jet ℚ) k := Vector.ofFn fun i => ⟨i.val+1,3,0⟩
        let e := Env.cons v (Env.cons u Env.nil)
        let w : Vector ℚ k := Vector.ofFn fun i => (i.val : ℚ)-1
        let j := jet c x e
        let expected := referenceJet d x p e
        unless equalJets j expected do throw (IO.userError "generated scheduled jet mismatch")
        let ev := e.map Jet.value
        let xv := fun i => (x i).value
        let z := value c xv ev
        unless z.toList == (reference d xv p ev).toList do throw (IO.userError "generated primal mismatch")
        let b := valueAndVjp c xv ev w
        unless b.output.toList == z.toList do throw (IO.userError "generated reverse value mismatch")
        unless UnifiedReverse.inner w (vmap Jet.first j) ==
          UnifiedReverse.envPair b.inputs (e.map Jet.first) + MixedPullback.pair b.params (fun i => (x i).first) do
          throw (IO.userError "generated reverse duality mismatch")
        -- Check every parameter coordinate with independent dense forward jets.
        let zeroDir := ev.map (fun a => (⟨a,0,0⟩ : Jet ℚ))
        for i in List.range 3 do
          let basis := fun j => (⟨xv j, if j == i then 1 else 0,0⟩ : Jet ℚ)
          let q := referenceJet d basis p zeroDir
          unless MixedPullback.atParam b.params i == UnifiedReverse.inner w (vmap Jet.first q) do
            throw (IO.userError "generated coordinate mismatch")
          coordinateChecks := coordinateChecks+1
        count := count+1
  -- A fresh plan is necessary when fixed data changes. Old plans remain
  -- immutable; different parameter values do not require recompilation.
  let a : Fin 1 → Fin 1 → Staging.Coeff ℚ := fun _ _ => .add (.data 0) (.active 0)
  let p : Source ℚ [1] 1 := .bind (.apply a .here) (.output .here)
  let c := compile 1 1 1 (fun _ => 2) p
  let c' := compile 1 1 1 (fun _ => 5) p
  let e := Env.cons (Vector.ofFn (fun _ : Fin 1 => (3 : ℚ))) Env.nil
  unless (value c (fun _ => 1) e).toList == [9] && (value c' (fun _ => 1) e).toList == [18] &&
    (value c (fun _ => 4) e).toList == [18] && (value c (fun _ => 1) e).toList == [9] do
    throw (IO.userError "fixed data / active parameter lifetime")
  let dead := compile 1 1 1 (fun _ => (0 : ℚ)) UnifiedSchedule.deadFixture
  unless liveInstructions dead == 1 do throw (IO.userError "dead graph instruction")
  IO.println s!"PASS unified compiler: {count} generated evaluations, {coordinateChecks} parameter coordinate checks, fixed data lifetime and dead code fixtures"

end AxiomADResearch.UnifiedCompiler
