import StructuredWire

namespace AxiomADResearch.PackedRowsWire

open AxiomADResearch.StructuredWire
open scoped BigOperators
variable {K : Type} [Field K]

/-- A row payload is exactly the consecutive coefficients starting at `start`.
The decoder checks the interval against the column dimension before producing
an intrinsically valid packed row. -/
structure Row (K : Type) (n : Nat) where
  start : Nat
  values : List K
  fits : start+values.length ≤ n

def encodeRow {n : Nat} (r : Row K n) : Nat × List K := (r.start,r.values)
def decodeRow (n : Nat) (raw : Nat × List K) : Option (Row K n) :=
  if h : raw.1+raw.2.length ≤ n then some ⟨raw.1,raw.2,h⟩ else none

omit [Field K] in
theorem row_roundtrip {n : Nat} (r : Row K n) : decodeRow n (encodeRow r) = some r := by
  cases r with
  | mk s v h => simp [decodeRow,encodeRow,h]

omit [Field K] in
theorem row_reject {n : Nat} (raw : Nat × List K) (h : n < raw.1+raw.2.length) :
    decodeRow n raw = none := by simp [decodeRow,not_le.mpr h]

omit [Field K] in
theorem row_index {n : Nat} (r : Row K n) (k : Fin r.values.length) : r.start+k.val < n := by
  have := r.fits
  omega

def entries {n : Nat} (r : Row K n) : List (Fin n × K) :=
  List.ofFn fun k : Fin r.values.length => (⟨r.start+k.val,row_index r k⟩,r.values[k.val])

def toStore {m n : Nat} (rows : Vector (Row K n) m) : Store K m n :=
  .csr (Vector.ofFn fun i => entries (rows.get i))

def packedAction {m n : Nat} (rows : Vector (Row K n) m) (x : Fin n → K) : Fin m → K :=
  fun i => rowApply (entries (rows.get i)) x

def packedReverse {m n : Nat} (rows : Vector (Row K n) m) (w : Fin m → K) : Fin n → K :=
  fun j => ∑ i, rowScatter (entries (rows.get i)) (w i) j

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

theorem packed_action {m n : Nat} (rows : Vector (Row K n) m) (x : Fin n → K) :
    packedAction rows x = (denoteStore (toStore rows)).mulVec x := by
  rw [← store_action]
  funext i
  simp [packedAction,toStore,applyStore,get_ofFn']

theorem packed_reverse {m n : Nat} (rows : Vector (Row K n) m) (w : Fin m → K) :
    packedReverse rows w = (denoteStore (toStore rows)).transpose.mulVec w := by
  rw [← store_reverse]
  funext j
  simp [packedReverse,toStore,reverseStore,get_ofFn']

/-- This is the same clipped row-range arithmetic as the native `band` loader.
A rectangular band can contain empty rows. Triangles specialize either
bandwidth to zero; blocks use the analogous contiguous column intervals. -/
def bandStart (n i lo : Nat) : Nat := min n (i-lo)
def bandEnd (n i hi : Nat) : Nat := min n (i+hi+1)
def bandWidth (n i lo hi : Nat) : Nat := bandEnd n i hi-bandStart n i lo

theorem band_range (n i lo hi : Nat) :
    bandStart n i lo + bandWidth n i lo hi = bandEnd n i hi ∧ bandEnd n i hi ≤ n := by
  simp only [bandWidth,bandStart,bandEnd]
  omega

theorem band_index (n i lo hi : Nat) (k : Fin (bandWidth n i lo hi)) :
    bandStart n i lo+k.val < n := by
  obtain ⟨h₁,h₂⟩ := band_range n i lo hi
  have hk := k.isLt
  omega

/-- A contiguous row in a block with known start and width stays inside the
whole matrix if that block's column interval has been checked. -/
theorem block_index (n start width : Nat) (h : start+width ≤ n) (j : Fin width) : start+j.val < n := by omega

/-- Bounds for the flat row payload address used by the native row-offset
representation, with empty rows handled by the absence of a local index. -/
theorem packed_offset (total offset width : Nat) (h : offset+width ≤ total) (k : Fin width) : offset+k.val < total := by omega

end AxiomADResearch.PackedRowsWire
