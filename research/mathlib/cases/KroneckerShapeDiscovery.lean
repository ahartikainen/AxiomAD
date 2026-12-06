import KroneckerRecognition
import Mathlib.Logic.Equiv.Fin.Basic

namespace AxiomADResearch.KroneckerShapes

open AxiomADResearch

/-- Positive dimension factors in the flat, row-major indexing convention. -/
structure Split (n : Nat) where
  a : Nat
  b : Nat
  product : a * b = n
  apos : 0 < a
  bpos : 0 < b

def splits (n : Nat) : List (Split n) :=
  (List.range (n+1)).filterMap fun a =>
    let b := n/a
    if h : a*b = n ∧ 0 < a ∧ 0 < b then some ⟨a,b,h.1,h.2.1,h.2.2⟩ else none

theorem splits_complete {n : Nat} (s : Split n) : s ∈ splits n := by
  rcases s with ⟨a,b,h,ha,hb⟩
  have hal : a ≤ n := h ▸ Nat.le_mul_of_pos_right a hb
  have hd : n/a = b := by rw [← h, Nat.mul_div_cancel_left _ ha]
  apply List.mem_filterMap.mpr
  refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
  simp [hd, h, ha, hb]

def flat {n : Nat} (s : Split n) : Fin s.a × Fin s.b ≃ Fin n :=
  finProdFinEquiv.trans (finCongr s.product)

variable {K : Type} [Field K] [DecidableEq K] {m n : Nat}

def reshaped (A : Matrix (Fin m) (Fin n) K) (r : Split m) (c : Split n) :
    Kronecker.Big K r.a c.a r.b c.b := fun i j => A (flat r i) (flat c j)

structure Candidate (K : Type) (m n : Nat) where
  rows : Split m
  cols : Split n
  factors : Kronecker.Factors K rows.a cols.a rows.b cols.b

def denote (p : Candidate K m n) : Matrix (Fin m) (Fin n) K := fun i j =>
  Kronecker.entry p.factors ((flat p.rows).symm i) ((flat p.cols).symm j)

def trial (A : Matrix (Fin m) (Fin n) K) (r : Split m) (c : Split n) : Option (Candidate K m n) :=
  (Kronecker.recognize (reshaped A r c)).map fun f => ⟨r,c,f⟩

def discover (A : Matrix (Fin m) (Fin n) K) : List (Candidate K m n) :=
  (splits m).flatMap fun r => (splits n).filterMap fun c => trial A r c

theorem trial_sound (A : Matrix (Fin m) (Fin n) K) (r : Split m) (c : Split n)
    (p : Candidate K m n) (h : trial A r c = some p) : denote p = A := by
  unfold trial at h
  cases hr : Kronecker.recognize (reshaped A r c) with
  | none => simp [hr] at h
  | some f =>
    simp only [hr, Option.map_some, Option.some.injEq] at h
    subst p
    ext i j
    have hs := Kronecker.recognized _ _ hr ((flat r).symm i) ((flat c).symm j)
    simpa [denote, reshaped] using hs.symm

theorem discovery_sound (A : Matrix (Fin m) (Fin n) K) (p : Candidate K m n)
    (h : p ∈ discover A) : denote p = A := by
  obtain ⟨r,_,hc⟩ := List.mem_flatMap.mp h
  obtain ⟨c,_,ht⟩ := List.mem_filterMap.mp hc
  exact trial_sound A r c p ht

/-- Every positive ordered pair of factor shapes is searched, including the
trivial splits. An optimizer must score/reject unprofitable candidates. -/
theorem discovery_complete (A : Matrix (Fin m) (Fin n) K) (r : Split m) (c : Split n)
    (U : Matrix (Fin r.a) (Fin c.a) K) (V : Matrix (Fin r.b) (Fin c.b) K)
    (h : ∀ i j, reshaped A r c i j = U i.1 j.1 * V i.2 j.2) :
    ∃ p ∈ discover A, p.rows = r ∧ p.cols = c := by
  obtain ⟨f,hf⟩ := Kronecker.complete _ U V h
  refine ⟨⟨r,c,f⟩, ?_, rfl, rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨r,splits_complete r,?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨c,splits_complete c,by simp [trial,hf]⟩

/-- Flat row-major action through the factorized implementation. -/
def run (p : Candidate K m n) (x : Fin n → K) : Fin m → K :=
  let y := Kronecker.action p.factors (fun j => x (flat p.cols j))
  fun i => y ((flat p.rows).symm i)

omit [DecidableEq K] in
theorem run_sound (p : Candidate K m n) (x : Fin n → K) : run p x = (denote p).mulVec x := by
  funext i
  unfold run
  rw [Kronecker.factor_action]
  simp only [Matrix.mulVec, dotProduct, denote]
  exact (Fintype.sum_equiv (flat p.cols) _ _ (fun j => by simp))

def runTranspose (p : Candidate K m n) (w : Fin m → K) : Fin n → K :=
  let y := Kronecker.action (Kronecker.transposeFactors p.factors) (fun i => w (flat p.rows i))
  fun j => y ((flat p.cols).symm j)

omit [DecidableEq K] in
theorem transpose_sound (p : Candidate K m n) (w : Fin m → K) :
    runTranspose p w = (denote p).transpose.mulVec w := by
  funext j
  unfold runTranspose
  rw [Kronecker.factor_action]
  simp only [Matrix.mulVec, dotProduct, denote, Matrix.transpose_apply, Kronecker.transpose_entry]
  exact Fintype.sum_equiv (flat p.rows) _ _ (fun i => by simp)

#eval do
  let r : Split 6 := ⟨2,3,by decide,by decide,by decide⟩
  let c : Split 8 := ⟨2,4,by decide,by decide,by decide⟩
  let a : Matrix (Fin 6) (Fin 8) ℚ := fun i j =>
    let p := (flat r).symm i
    let q := (flat c).symm j
    (p.1.val + q.1.val + 1) * (p.2.val + q.2.val + 2)
  let some p := (discover a).find? (fun (p : Candidate ℚ 6 8) => p.rows.a == 2 && p.cols.a == 2) |
    throw (IO.userError "nontrivial unknown factor dimensions missed")
  unless (List.finRange 6).all (fun i => run p (fun j => j.val+1) i == a.mulVec (fun j => j.val+1) i) do
    throw (IO.userError "flat factor action")
  unless (splits 0).isEmpty do throw (IO.userError "empty dimension policy")
  IO.println "PASS positive factor-shape discovery and flat action fixtures"

end AxiomADResearch.KroneckerShapes
