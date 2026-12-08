import Lean

namespace AxiomADResearch.IntegerDiscreteContracts

/-- Inclusive machine bounds. All arithmetic in this reference is on exact
    unbounded mathematical integers, not overflowing machine integers. -/
structure Bounds where
  lower : Int
  upper : Int

def fits (b : Bounds) (x : Int) : Prop := b.lower ≤ x ∧ x ≤ b.upper
instance (b : Bounds) (x : Int) : Decidable (fits b x) :=
  inferInstanceAs (Decidable (_ ∧ _))

def unsigned (bits : Nat) : Bounds := ⟨0, (2:Int)^bits-1⟩
/-- Use a positive width for signed machine words. -/
def signed (bits : Nat) : Bounds := ⟨-((2:Int)^(bits-1)), (2:Int)^(bits-1)-1⟩

def checked (b : Bounds) (x : Int) : Option Int :=
  if fits b x then some x else none

theorem checked_some (b : Bounds) (x y : Int) :
    checked b x = some y ↔ fits b x ∧ x = y := by
  by_cases h : fits b x <;> simp [checked, h]

theorem checked_none (b : Bounds) (x : Int) :
    checked b x = none ↔ ¬ fits b x := by
  by_cases h : fits b x <;> simp [checked, h]

/-- A widening conversion is exact whenever the target interval contains the
    source interval. A narrowing conversion rejects out-of-range values. -/
theorem widen_exact (src dst : Bounds) (x : Int)
    (hl : dst.lower ≤ src.lower) (hu : src.upper ≤ dst.upper)
    (h : fits src x) : checked dst x = some x := by
  apply (checked_some _ _ _).mpr
  unfold fits at *
  exact ⟨⟨by omega, by omega⟩, rfl⟩

/-- Generic checked integer binary operations: reject invalid operands as
    well as unrepresentable outputs. -/
inductive Op where | add | sub | mul

def eval (op : Op) (x y : Int) : Int :=
  match op with | .add => x+y | .sub => x-y | .mul => x*y

def checkedOp (b : Bounds) (op : Op) (x y : Int) : Option Int :=
  if fits b x ∧ fits b y then checked b (eval op x y) else none

theorem checkedOp_some (b : Bounds) (op : Op) (x y z : Int) :
    checkedOp b op x y = some z ↔
      fits b x ∧ fits b y ∧ fits b (eval op x y) ∧ eval op x y = z := by
  by_cases h : fits b x ∧ fits b y
  · simp [checkedOp, h, checked_some]
  · rw [checkedOp, ite_eq_right h]
    constructor
    · intro he; contradiction
    · rintro ⟨hx,hy,_,_⟩
      exact False.elim (h ⟨hx,hy⟩)

/-- Rust-style truncation toward zero, not Euclidean division. The zero
    divisor and signed MIN divided by -1 overflow cannot return a successful pair. -/
def checkedDivRem (b : Bounds) (x y : Int) : Option (Int × Int) :=
  if fits b x ∧ fits b y ∧ y ≠ 0 ∧ fits b (x.tdiv y) ∧ fits b (x.tmod y)
  then some (x.tdiv y, x.tmod y) else none

theorem checkedDivRem_some (b : Bounds) (x y q r : Int) :
    checkedDivRem b x y = some (q,r) ↔
      (fits b x ∧ fits b y ∧ y ≠ 0 ∧ fits b (x.tdiv y) ∧ fits b (x.tmod y)) ∧
      x.tdiv y = q ∧ x.tmod y = r := by
  by_cases h : fits b x ∧ fits b y ∧ y ≠ 0 ∧ fits b (x.tdiv y) ∧ fits b (x.tmod y)
  · simp [checkedDivRem, h]
  · simp [checkedDivRem, h]

theorem divRem_reconstruct (b : Bounds) (x y q r : Int)
    (h : checkedDivRem b x y = some (q,r)) : y*q+r = x := by
  obtain ⟨_,hq,hr⟩ := (checkedDivRem_some b x y q r).mp h
  rw [← hq, ← hr]
  exact Int.mul_tdiv_add_tmod x y

theorem divRem_nonzero (b : Bounds) (x y q r : Int)
    (h : checkedDivRem b x y = some (q,r)) : y ≠ 0 :=
  ((checkedDivRem_some b x y q r).mp h).1.2.2.1

theorem divRem_zero (b : Bounds) (x : Int) : checkedDivRem b x 0 = none := by
  simp [checkedDivRem]

theorem divRem_remainder_bound (b : Bounds) (x y q r : Int)
    (h : checkedDivRem b x y = some (q,r)) : r.natAbs < y.natAbs := by
  obtain ⟨hc,_,hr⟩ := (checkedDivRem_some b x y q r).mp h
  rw [← hr, Int.natAbs_tmod]
  exact Nat.mod_lt _ (by have := hc.2.2.1; omega)

/-- Wrapping arithmetic uses residues, not a failed checked operation. -/
def wrap (modulus x : Int) : Int := x % modulus

theorem wrap_range (m x : Int) (hm : 0 < m) : 0 ≤ wrap m x ∧ wrap m x < m :=
  ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩

theorem wrap_exact (m x : Int) (hl : 0 ≤ x) (hu : x < m) : wrap m x = x :=
  Int.emod_eq_of_lt hl hu

theorem wrap_idempotent (m x : Int) : wrap m (wrap m x) = wrap m x :=
  Int.emod_emod x m

theorem wrap_add (m x y : Int) : wrap m (x+y) = wrap m (wrap m x+wrap m y) :=
  Int.add_emod x y m

theorem wrap_mul (m x y : Int) : wrap m (x*y) = wrap m (wrap m x*wrap m y) :=
  Int.mul_emod x y m

/-- Saturation is different from both wrapping and checked arithmetic. -/
def saturate (b : Bounds) (x : Int) : Int := max b.lower (min b.upper x)

theorem saturate_fits (b : Bounds) (x : Int) (h : b.lower ≤ b.upper) :
    fits b (saturate b x) := by
  unfold fits saturate
  omega

theorem saturate_exact (b : Bounds) (x : Int) (h : fits b x) : saturate b x = x := by
  unfold fits saturate at *
  omega

/-- Discrete differentiation is a separate operator. Its shifted product
    rule is not the ordinary continuous product rule. -/
def delta (f : Int → Int) (n : Int) : Int := f (n+1)-f n

theorem delta_add (f g : Int → Int) (n : Int) :
    delta (fun x => f x+g x) n = delta f n+delta g n := by
  simp only [delta]
  omega

theorem delta_product (f g : Int → Int) (n : Int) :
    delta (fun x => f x*g x) n = delta f n*g (n+1)+f n*delta g n := by
  simp only [delta, Int.sub_mul, Int.mul_sub]
  omega

/-- Validated categories are finite indices, not reals to differentiate. -/
def category (k i : Nat) : Option (Fin k) := if h : i < k then some ⟨i,h⟩ else none

theorem category_sound (k i : Nat) (c : Fin k) (h : category k i = some c) : c.val = i := by
  unfold category at h
  split at h
  · cases h; rfl
  · contradiction

theorem category_none (k i : Nat) : category k i = none ↔ k ≤ i := by
  by_cases h : i < k <;> simp [category,h] <;> omega

-- Rejection and exactness examples include signed overflow and negative division.
example : checkedOp (signed 8) .add 127 1 = none := by decide
example : checkedOp (unsigned 8) .sub 0 1 = none := by decide
example : checkedDivRem (signed 8) (-128) (-1) = none := by decide
example : checkedDivRem (signed 8) (-7) 3 = some (-2,-1) := by decide
example : wrap 256 (-1) = 255 := by decide
example : saturate (signed 8) 200 = 127 := by decide
example : category 3 3 = none := by decide

end AxiomADResearch.IntegerDiscreteContracts
