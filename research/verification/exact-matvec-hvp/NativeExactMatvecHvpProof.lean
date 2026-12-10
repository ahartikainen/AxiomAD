import NativeExactMatvecPullbackProof
import NativeExactMatvecHvpCalculus

namespace AxiomADResearch.NativeExactMatvecHvpProof
open Aeneas Aeneas.Std Result native_guards exact_matvec exact_matvec_pullback
open NativeExactArithmeticProof NativeExactArithmeticAdmission NativeExactArithmeticPolicyUnique
open NativeExactDotProof NativeExactMatvecProof NativeExactMatvecPullbackProof
open NativeExactMatvecHvpCalculus
set_option autoImplicit false
set_option maxHeartbeats 600000

def columnHvpPost (a : Words) (v : Seeds) (cols col : Usize) (o : Option Pair) : Prop :=
  columnPost a v cols col o ∧
  ∀ z, o=some z → ∃ h : columnShape a.length v.length cols.val col.val,
    wordDecode z.2 = some (columnT a v cols.val col.val v.length) ∧
    (columnT a v cols.val col.val v.length : ℝ) = NativeExactMatvecPullbackCalculus.gradX
      (realMatrix a v.length cols.val ActiveWord.direction) (realSeed v) ⟨col.val,h.1⟩ ∧
    ∀ x dx : Fin cols.val → ℝ, ∀ s : ℝ, HasDerivAt (fun t : ℝ => partialX
      (fun i j => realMatrix a v.length cols.val ActiveWord.value i j +
        t*realMatrix a v.length cols.val ActiveWord.direction i j)
      (fun j => x j+t*dx j) (realSeed v) ⟨col.val,h.1⟩)
      (columnT a v cols.val col.val v.length : ℝ) s

def matrixHvpPost (len : Usize) (x : Words) (v : Seeds) (row col : Usize) (o : Option Pair) : Prop :=
  matrixPost len x v row col o ∧
  ∀ z, o=some z → ∃ h : matrixShape len.val v.length x.length row.val col.val,
    wordDecode z.2 = some (laneTangent (matrixLane x v row.val col.val)) ∧
    (laneTangent (matrixLane x v row.val col.val) : ℝ) = NativeExactMatvecPullbackCalculus.gradA
      (vectorReal x ActiveWord.direction) (realSeed v) ⟨row.val,h.1⟩ ⟨col.val,h.2.1⟩ ∧
    ∀ a da : Fin v.length → Fin x.length → ℝ, ∀ s : ℝ, HasDerivAt (fun t : ℝ => partialA
      (fun i j => a i j+t*da i j)
      (fun j => vectorReal x ActiveWord.value j+t*vectorReal x ActiveWord.direction j)
      (realSeed v) ⟨row.val,h.1⟩ ⟨col.val,h.2.1⟩)
      (laneTangent (matrixLane x v row.val col.val) : ℝ) s

theorem column_policy_hvp (a : Words) (v : Seeds) (cols col : Usize) (o : Option Pair)
    (hp : columnPolicy a v cols col o) : columnHvpPost a v cols col o := by
  refine ⟨column_policy_value a v cols col o hp,?_⟩
  intro z hz
  subst o
  unfold columnPolicy at hp
  split at hp
  next hs =>
    obtain ⟨_,_,ht⟩ := column_prefix_value a v _ _ _ z hp
    refine ⟨hs,ht,column_tangent_real a v _ ⟨col.val,hs.1⟩,?_⟩
    intro x dx s
    rw [column_tangent_real a v _ ⟨col.val,hs.1⟩]
    exact objective_hvp_x _ _ x dx _ _ s
  next hs => contradiction

theorem matrix_policy_hvp (len : Usize) (x : Words) (v : Seeds) (row col : Usize) (o : Option Pair)
    (hp : matrixPolicy len x v row col o) : matrixHvpPost len x v row col o := by
  refine ⟨matrix_policy_value len x v row col o hp,?_⟩
  intro z hz
  subst o
  unfold matrixPolicy at hp
  split at hp
  next hs =>
    obtain ⟨_,_,ht⟩ := matrix_pair_value _ z hp
    refine ⟨hs,ht,matrix_tangent_real x v ⟨row.val,hs.1⟩ ⟨col.val,hs.2.1⟩,?_⟩
    intro a da s
    rw [matrix_tangent_real x v ⟨row.val,hs.1⟩ ⟨col.val,hs.2.1⟩]
    exact objective_hvp_a a da _ _ _ _ _ s
  next hs => contradiction

/-- The actual native two-word result refines both the classical VJP and HVP.
    No caller-provided shape, domain or finiteness premise. -/
theorem column_hvp_complete (a : Words) (v : Seeds) (cols col : Usize) :
    CompletePolicyRefinement (exact_matvec_pullback_x a v cols col) (columnPolicy a v cols col) (columnHvpPost a v cols col) := by
  apply complete_policy_refinement _ (column_functional a v cols col)
  apply WP.spec_mono (column_policy a v cols col)
  intro r hr
  exact ⟨hr,column_policy_hvp a v cols col r hr⟩

theorem matrix_hvp_complete (len : Usize) (x : Words) (v : Seeds) (row col : Usize) :
    CompletePolicyRefinement (exact_matvec_pullback_a len x v row col) (matrixPolicy len x v row col) (matrixHvpPost len x v row col) := by
  apply complete_policy_refinement _ (matrix_functional len x v row col)
  apply WP.spec_mono (matrix_policy len x v row col)
  intro r hr
  exact ⟨hr,matrix_policy_hvp len x v row col r hr⟩

end AxiomADResearch.NativeExactMatvecHvpProof
