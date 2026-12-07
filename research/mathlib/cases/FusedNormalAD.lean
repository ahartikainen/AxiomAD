import FusedNormalContract
import IndexedOperators

namespace AxiomADResearch.FusedNormalAD
open scoped BigOperators
open FusedNormalContract (lane lane_jvp)
open IndexedOperators (gather scatter scatterLoop scatterLoop_correct gather_pair)

/-- The two legal lane mappings, with bounds checked in the type. The
runtime's shape validation must produce a corresponding witness. -/
inductive Broadcast (n : Nat) : Nat → Type where
  | scalar : Broadcast n 1
  | vector : Broadcast n n

def Broadcast.index : Broadcast n m → Fin n → Fin m
  | .scalar, _ => 0
  | .vector, i => i

theorem broadcast_index_bound (b : Broadcast n m) (i : Fin n) :
    (b.index i).val < m := (b.index i).isLt

theorem scalar_index (i : Fin n) : (Broadcast.scalar.index i).val = 0 := rfl

theorem vector_index (i : Fin n) : Broadcast.vector.index i = i := rfl

/-- Exact normalized residual scores. Rational instances are executable. -/
def score {K : Type} [Field K] (y m s k : K) : K × K × K :=
  let z := (y-m)/s
  (-z/s, z/s, (z^2-k)/s)

def scoreTangent {K : Type} [Field K] (y m s k dy dm ds : K) : K × K × K :=
  let z := (y-m)/s
  let dz := (dy-dm-z*ds)/s
  (-dz/s+z*ds/s^2, dz/s-z*ds/s^2, 2*z*dz/s-(z^2-k)*ds/s^2)

theorem score_jvp (y m s : ℝ → ℝ) (dy dm ds k c x : ℝ)
    (hy : HasDerivAt y dy x) (hm : HasDerivAt m dm x)
    (hs : HasDerivAt s ds x) (hp : 0 < s x) :
    HasDerivAt (fun t => lane (y t) (m t) (s t) k c)
      ((score (y x) (m x) (s x) k).1*dy +
       (score (y x) (m x) (s x) k).2.1*dm +
       (score (y x) (m x) (s x) k).2.2*ds) x := by
  apply (lane_jvp y m s dy dm ds k c x hy hm hs hp).congr_deriv
  unfold score
  field_simp [ne_of_gt hp]

theorem score_tangent (y m s : ℝ → ℝ) (dy dm ds k x : ℝ)
    (hy : HasDerivAt y dy x) (hm : HasDerivAt m dm x)
    (hs : HasDerivAt s ds x) (hp : 0 < s x) :
    let h := scoreTangent (y x) (m x) (s x) k dy dm ds
    HasDerivAt (fun t => (score (y t) (m t) (s t) k).1) h.1 x ∧
    HasDerivAt (fun t => (score (y t) (m t) (s t) k).2.1) h.2.1 x ∧
    HasDerivAt (fun t => (score (y t) (m t) (s t) k).2.2) h.2.2 x := by
  have hn := ne_of_gt hp
  have hz := (hy.sub hm).div hs hn
  have hz' : HasDerivAt (fun t => (y t-m t)/s t)
      ((dy-dm-(y x-m x)/s x*ds)/s x) x := by
    apply hz.congr_deriv
    simp only [Pi.sub_apply]
    field_simp [hn]
  constructor
  · apply (hz'.neg.div hs hn).congr_deriv
    simp only [scoreTangent, Pi.neg_apply]
    field_simp [hn]
    ring
  constructor
  · apply (hz'.div hs hn).congr_deriv
    simp only [scoreTangent]
    field_simp [hn]
  · apply (((hz'.pow 2).sub_const k).div hs hn).congr_deriv
    simp only [scoreTangent, Nat.reduceSub, pow_one, Pi.pow_apply]
    field_simp [hn]
    ring

/-- Shared destination scores must accumulate, rather than overwrite.
    This exact fold follows the lane-ordered additions of the kernel. -/
def accumulate {K : Type} [Field K] (b : Broadcast n m) (v : Fin n → K) : Fin m → K :=
  scatterLoop ((List.finRange n).map fun i => (b.index i,v i)) (fun _ => 0)

theorem accumulate_correct {K : Type} [Field K] (b : Broadcast n m) (v : Fin n → K) :
    accumulate b v = scatter b.index v := scatterLoop_correct b.index v

theorem accumulate_pair {K : Type} [Field K] (b : Broadcast n m) (v : Fin n → K) (d : Fin m → K) :
    (∑ j, accumulate b v j * d j) = ∑ i, v i * d (b.index i) := by
  rw [accumulate_correct]
  exact (gather_pair b.index d v).symm

noncomputable def target (by_ : Broadcast n ny) (bm : Broadcast n nm) (bs : Broadcast n ns)
    (y : Fin ny → ℝ) (m : Fin nm → ℝ) (s : Fin ns → ℝ) (k c : ℝ) : ℝ :=
  ∑ i, lane (y (by_.index i)) (m (bm.index i)) (s (bs.index i)) k c

def pullback {K : Type} [Field K] (by_ : Broadcast n ny) (bm : Broadcast n nm) (bs : Broadcast n ns)
    (y : Fin ny → K) (m : Fin nm → K) (s : Fin ns → K) (k w : K) :
    (Fin ny → K) × (Fin nm → K) × (Fin ns → K) :=
  let g i := score (y (by_.index i)) (m (bm.index i)) (s (bs.index i)) k
  (accumulate by_ (fun i => w*(g i).1), accumulate bm (fun i => w*(g i).2.1),
    accumulate bs (fun i => w*(g i).2.2))

/-- Full JVP / seeded VJP pairing along differentiable argument curves. -/
theorem pullback_pair (by_ : Broadcast n ny) (bm : Broadcast n nm) (bs : Broadcast n ns)
    (y : Fin ny → ℝ → ℝ) (m : Fin nm → ℝ → ℝ) (s : Fin ns → ℝ → ℝ)
    (dy : Fin ny → ℝ) (dm : Fin nm → ℝ) (ds : Fin ns → ℝ) (k c w x : ℝ)
    (hy : ∀ j, HasDerivAt (y j) (dy j) x)
    (hm : ∀ j, HasDerivAt (m j) (dm j) x)
    (hs : ∀ j, HasDerivAt (s j) (ds j) x) (hp : ∀ j, 0 < s j x) :
    let g := pullback by_ bm bs (fun j => y j x) (fun j => m j x) (fun j => s j x) k w
    HasDerivAt (fun t => w * target by_ bm bs (fun j => y j t) (fun j => m j t) (fun j => s j t) k c)
      ((∑ j, g.1 j * dy j) + (∑ j, g.2.1 j * dm j) + (∑ j, g.2.2 j * ds j)) x := by
  dsimp only [pullback, target]
  simp only [accumulate_pair]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have he : (fun t => w * ∑ i, lane (y (by_.index i) t) (m (bm.index i) t) (s (bs.index i) t) k c) =
      fun t => ∑ i, w * lane (y (by_.index i) t) (m (bm.index i) t) (s (bs.index i) t) k c := by
    funext t
    rw [Finset.mul_sum]
  rw [he]
  apply HasDerivAt.fun_sum
  intro i _
  apply ((score_jvp (y (by_.index i)) (m (bm.index i)) (s (bs.index i))
    (dy (by_.index i)) (dm (bm.index i)) (ds (bs.index i)) k c x
    (hy _) (hm _) (hs _) (hp _)).const_mul w).congr_deriv
  ring

/-- Derivative of the seeded pullback. With w=1 and dw=0 this is the HVP;
    arbitrary seed tangents are needed by reverse-over-forward composition. -/
def mixedPullback {K : Type} [Field K] (by_ : Broadcast n ny) (bm : Broadcast n nm) (bs : Broadcast n ns)
    (y dy : Fin ny → K) (m dm : Fin nm → K) (s ds : Fin ns → K) (k w dw : K) :
    (Fin ny → K) × (Fin nm → K) × (Fin ns → K) :=
  let g i := score (y (by_.index i)) (m (bm.index i)) (s (bs.index i)) k
  let h i := scoreTangent (y (by_.index i)) (m (bm.index i)) (s (bs.index i)) k
    (dy (by_.index i)) (dm (bm.index i)) (ds (bs.index i))
  (accumulate by_ (fun i => dw*(g i).1+w*(h i).1),
   accumulate bm (fun i => dw*(g i).2.1+w*(h i).2.1),
   accumulate bs (fun i => dw*(g i).2.2+w*(h i).2.2))

private theorem scatter_derivative (b : Broadcast n m) (f : Fin n → ℝ → ℝ)
    (d : Fin n → ℝ) (x : ℝ) (hf : ∀ i, HasDerivAt (f i) (d i) x) (j : Fin m) :
    HasDerivAt (fun t => accumulate b (fun i => f i t) j) (accumulate b d j) x := by
  simp only [accumulate_correct, scatter]
  apply HasDerivAt.fun_sum
  intro i _
  by_cases h : b.index i = j
  · simp only [h, ite_true]
    exact hf i
  · simp only [h, ite_false]
    exact hasDerivAt_const x 0

theorem mixed_pullback_correct (by_ : Broadcast n ny) (bm : Broadcast n nm) (bs : Broadcast n ns)
    (y : Fin ny → ℝ → ℝ) (m : Fin nm → ℝ → ℝ) (s : Fin ns → ℝ → ℝ) (w : ℝ → ℝ)
    (dy : Fin ny → ℝ) (dm : Fin nm → ℝ) (ds : Fin ns → ℝ) (dw k x : ℝ)
    (hy : ∀ j, HasDerivAt (y j) (dy j) x)
    (hm : ∀ j, HasDerivAt (m j) (dm j) x)
    (hs : ∀ j, HasDerivAt (s j) (ds j) x) (hw : HasDerivAt w dw x) (hp : ∀ j, 0 < s j x) :
    let g t := pullback by_ bm bs (fun j => y j t) (fun j => m j t) (fun j => s j t) k (w t)
    let h := mixedPullback by_ bm bs (fun j => y j x) dy (fun j => m j x) dm
      (fun j => s j x) ds k (w x) dw
    (∀ j, HasDerivAt (fun t => (g t).1 j) (h.1 j) x) ∧
    (∀ j, HasDerivAt (fun t => (g t).2.1 j) (h.2.1 j) x) ∧
    (∀ j, HasDerivAt (fun t => (g t).2.2 j) (h.2.2 j) x) := by
  have h i := score_tangent (y (by_.index i)) (m (bm.index i)) (s (bs.index i))
    (dy (by_.index i)) (dm (bm.index i)) (ds (bs.index i)) k x (hy _) (hm _) (hs _) (hp _)
  dsimp only [pullback, mixedPullback]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    apply scatter_derivative
    intro i
    exact hw.mul (h i).1
  · intro j
    apply scatter_derivative
    intro i
    exact hw.mul (h i).2.1
  · intro j
    apply scatter_derivative
    intro i
    exact hw.mul (h i).2.2

end AxiomADResearch.FusedNormalAD

-- Executable rational instance of the same proof model, independent of f64.
open AxiomADResearch.FusedNormalAD in
#eval show IO Unit from do
  let y : Fin 3 → ℚ := fun i => #[1, 3, -2][i]
  let mu : Fin 1 → ℚ := fun _ => 1/2
  let sigma : Fin 1 → ℚ := fun _ => 2
  let g := pullback Broadcast.vector Broadcast.scalar Broadcast.scalar y mu sigma 1 1
  let h := mixedPullback Broadcast.vector Broadcast.scalar Broadcast.scalar
    y (fun _ => 0) mu (fun _ => 1) sigma (fun _ => 0) 1 1 0
  unless (List.finRange 3).map g.1 == [-1/8, -5/8, 5/8] &&
      g.2.1 0 == 1/8 && g.2.2 0 == 3/32 &&
      (List.finRange 3).map h.1 == [1/4, 1/4, 1/4] &&
      h.2.1 0 == -3/4 && h.2.2 0 == -1/8 do
    throw (IO.userError "broadcast normal exact-rational fixture")
