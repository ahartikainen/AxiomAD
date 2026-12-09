import NativeScalarSweep

/-! Bind an independently requested normalized scalar graph to the direct
shared-register AD compiler and the extracted word/rational budget checker. -/
namespace AxiomADResearch.NativeScalarSweepBudget
open NativeScalarGraphCompiler NativeScalarGraphSymbolic NativeScalarGraphReal NativeScalarDAG NativeScalarSweep
open NativeTraceBudget NativeTraceBinding NativeArithmeticTrace NativeSignedError
open Aeneas Aeneas.Std Result native_guards

def inputRegs (k : Nat) : REnv k := Fin.val
def directionRegs (k : Nat) : REnv k := fun i => k+i.val
def unitRegs (base : Nat) (output : Fin m) : REnv m := fun i => if i = output then base-2 else base-3
def zeroRegs (base m : Nat) : REnv m := fun _ => base-3

def compileSweep (t : Tape k m) (output : Fin m) : Code × List Nat :=
  let base := k+k+3
  let r := sweep t base [] (inputRegs k) (directionRegs k) (unitRegs base output) (zeroRegs base m)
  (r.1,[r.2.primal output,r.2.tangent output] ++ List.ofFn r.2.adjoint ++ List.ofFn r.2.mixed)

theorem compileSweep_layout (t : Tape k m) (output : Fin m) :
    allRows rowLayout (k+k+3) (compileSweep t output).1 ∧
      ∀ i ∈ (compileSweep t output).2, i < k+k+3+(compileSweep t output).1.length := by
  have h := sweep_layout t (k+k+3) [] (inputRegs k) (directionRegs k)
    (unitRegs (k+k+3) output) (zeroRegs (k+k+3) m)
    (by omega) trivial (fun i => by simp [inputRegs]; omega) (fun i => by simp [directionRegs]; omega)
    (fun i => by simp [unitRegs]; split <;> omega) (fun i => by simp [zeroRegs])
  refine ⟨h.1,?_⟩
  intro i hi
  simp only [compileSweep,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_ofFn] at hi
  rcases hi with ((rfl | rfl) | ⟨j,rfl⟩) | ⟨j,rfl⟩
  · exact h.2.1 output
  · exact h.2.2.1 output
  · exact h.2.2.2.1 j
  · exact h.2.2.2.2 j

theorem compileSweep_sound (t : Tape k m) (output : Fin m) (x : Env (k+k)) (v : Nat → ℝ)
    (hp : prefixMeaning x v) (hr : allRows (rowMeaning v) (k+k+3) (compileSweep t output).1) :
    (compileSweep t output).2.map v = targets t output (interpret x (inputExpr k)) (interpret x (directionExpr k)) := by
  have hz : ∀ c : Fin 3, v (k+k+3-3+c.val) = (c.val : ℝ) := by simpa using hp.2
  have h := sweep_sound t (k+k+3) [] (inputRegs k) (directionRegs k)
    (unitRegs (k+k+3) output) (zeroRegs (k+k+3) m) v hz hr
  have hx : interpretRegs v (inputRegs k) = interpret x (inputExpr k) := by
    funext i; exact hp.1 ⟨i.val,by omega⟩
  have hd : interpretRegs v (directionRegs k) = interpret x (directionExpr k) := by
    funext i; exact hp.1 ⟨k+i.val,by omega⟩
  have hw : interpretRegs v (unitRegs (k+k+3) output) = unit output := by
    funext i
    by_cases h : i = output
    · have h1 := hz 1
      simpa [interpretRegs,unitRegs,unit,h,show k+k+3-2=k+k+1 by omega] using h1
    · have h0 := hz 0
      simpa [interpretRegs,unitRegs,unit,h] using h0
  have hdw : interpretRegs v (zeroRegs (k+k+3) m) = (fun _ => 0) := by
    funext i
    simpa [interpretRegs,zeroRegs] using hz 0
  dsimp only at h
  rw [hx,hd,hw,hdw] at h
  simp only [compileSweep,targets,List.map_append,List.map_cons,List.map_nil,List.map_ofFn]
  change [interpretRegs v _ output,interpretRegs v _ output] ++ List.ofFn (interpretRegs v _) ++ List.ofFn (interpretRegs v _) = _
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
  rfl

/-- Semantic equivalence with the original tree compiler. It does NOT claim
that the differently ordered floating-point computations are bit-identical. -/
theorem sweep_tree_equivalent (t : Tape k m) (output : Fin m) (x : Env (k+k))
    (v w : Nat → ℝ) (hv : prefixMeaning x v) (hw : prefixMeaning x w)
    (hcv : allRows (rowMeaning v) (k+k+3) (compileSweep t output).1)
    (hcw : allRows (rowMeaning w) (k+k+3) (compile t output).1) :
    (compileSweep t output).2.map v = (compile t output).2.map w := by
  rw [compileSweep_sound _ _ _ _ hv hcv,compile_sound _ _ _ _ hw hcw]

def sweepBound (t : Tape k m) (output : Fin m) (inputs directions expected : Words)
    (rows : Rows) (indices : Indices) : Prop :=
  prefixBound k inputs directions expected ∧ codeRows rows = (compileSweep t output).1 ∧
    outputRegs indices = (compileSweep t output).2

instance (t : Tape k m) (output : Fin m) (inputs directions expected : Words)
    (rows : Rows) (indices : Indices) : Decidable (sweepBound t output inputs directions expected rows indices) := by
  unfold sweepBound
  infer_instance

theorem sweep_program_exact (t : Tape k m) (output : Fin m) (inputs directions expected : Words)
    (rows : Rows) (indices : Indices) (h : sweepBound t output inputs directions expected rows indices) :
    (outputRegs indices).map (programExact expected rows) =
      targets t output (prefixEnv inputs k) (prefixEnv directions k) := by
  obtain ⟨hp,hr,hi⟩ := h
  have hlen := prefix_length k inputs directions expected hp
  have hl := (compileSweep_layout t output).1
  have hl' : allRows rowLayout expected.length (codeRows rows) := by rw [hlen,hr]; exact hl
  have hm := program_meaning expected rows hl'
  rw [hlen,hr] at hm
  have hx := prefix_meaning k inputs directions expected rows hp
  have hc := compileSweep_sound t output (prefixEnv expected (k+k)) (programExact expected rows) hx hm
  obtain ⟨hxi,hxd⟩ := prefix_inputs k inputs directions expected hp
  rw [hxi,hxd,← hi] at hc
  exact hc

def certifySweepBudget (t : Tape k m) (output : Fin m) (inputs directions expected : Words)
    (rows : Rows) (indices : Indices) (words actual : Words) : Result (Option (Array ℚ)) :=
  if sweepBound t output inputs directions expected rows indices then
    certifyBoundBudget expected rows indices words actual
  else ok none

theorem certifySweepBudget_spec (t : Tape k m) (output : Fin m) (inputs directions expected : Words)
    (rows : Rows) (indices : Indices) (words actual : Words) :
    certifySweepBudget t output inputs directions expected rows indices words actual ⦃ r => ∀ rs, r = some rs →
      (∀ j < indices.length, |wordReal actual.val[j]!.val -
        (targets t output (prefixEnv inputs k) (prefixEnv directions k))[j]!| ≤ (rs[indices.val[j]!.val]! : ℝ)) ⦄ := by
  unfold certifySweepBudget
  split
  next h =>
    have he := sweep_program_exact t output inputs directions expected rows indices h
    apply WP.spec_mono (certifyBoundBudget_program_spec expected rows indices words actual)
    intro r hr rs ht j hj
    have hh := (hr rs ht).1 j hj
    have hj' : j < indices.val.length := hj
    have hj'' : j < ((outputRegs indices).map (programExact expected rows)).length := by simp [outputRegs,hj']
    have hget := congrArg (fun l : List ℝ => l[j]!) he
    change ((outputRegs indices).map (programExact expected rows))[j]! = _ at hget
    rw [getElem!_pos ((outputRegs indices).map (programExact expected rows)) j hj''] at hget
    simp only [outputRegs,List.map_map,List.getElem_map,Function.comp_apply] at hget
    rw [getElem!_pos indices.val j hj'] at hh
    rw [hget] at hh
    simpa [getElem!_pos indices.val j hj'] using hh
  next _ => simp

end AxiomADResearch.NativeScalarSweepBudget
