import AxiomAD.HigherOrder

/-! Independent reference contracts for the expanded L4 campaign.
These are exact-ring or natural-number contracts, not native refinement. -/
namespace AxiomAD.L4Campaign

section Weights
variable {R : Type} [Lean.Grind.CommRing R]

def primalSeeds (w : Row (Dual R)) : Row R := w.map fun (i,c) => (i,c.primal)
def tangentSeeds (w : Row (Dual R)) : Row R := w.map fun (i,c) => (i,c.tangent)

theorem weighted_primal (w : Row (Dual R)) (x : Env (Dual R)) :
    (Row.apply x w).primal = Row.apply (fun i => (x i).primal) (primalSeeds w) := by
  induction w with
  | nil => change (Dual.ofNat (R := R) 0).primal = 0; simp [Dual.ofNat]; grind
  | cons p rest ih =>
    rcases p with ⟨i,c⟩
    change (Dual.add (Dual.mul c (x i)) (Row.apply x rest)).primal = _
    simp [Dual.add, Dual.mul, primalSeeds, Row.apply, ih]

theorem weighted_tangent (w : Row (Dual R)) (x : Env (Dual R)) :
    (Row.apply x w).tangent =
      Row.apply (fun i => (x i).tangent) (primalSeeds w) +
      Row.apply (fun i => (x i).primal) (tangentSeeds w) := by
  induction w with
  | nil => change (Dual.ofNat (R := R) 0).tangent = 0 + 0; simp [Dual.ofNat]; grind
  | cons p rest ih =>
    rcases p with ⟨i,c⟩
    change (Dual.add (Dual.mul c (x i)) (Row.apply x rest)).tangent = _
    simp [Dual.add, Dual.mul, primalSeeds, tangentSeeds, Row.apply, ih]
    grind

theorem workspace_variable_primal (g : Graph) (a : Array (Dual R)) (w : Row (Dual R))
    (hg : g.valid = true) (ha : a.size = g.registerCount)
    (hw : Dense.boundedRow w a.size) (j : Nat) :
    (Dense.read (g.vjpWorkspace a w).2 j).primal =
      Row.apply (fun k => Expr.eval (fun i => (Dense.read a i).primal)
        ((Program.symbolic g.instructions.toList Expr.input k).deriveAt j)) (primalSeeds w) := by
  rw [Graph.vjpWorkspace_sound g a w hg ha hw j, weighted_primal]
  congr 1
  funext k
  rw [← HigherOrder.deriveAt_eval]
  simpa only [Expr.jet_primal] using congrArg Dual.primal (Dual.eval_jet (R := R) ((Program.symbolic g.instructions.toList Expr.input k).deriveAt j) (fun i => (Dense.read a i).primal) (fun i => (Dense.read a i).tangent))

theorem workspace_variable_tangent (g : Graph) (a : Array (Dual R)) (w : Row (Dual R))
    (hg : g.valid = true) (ha : a.size = g.registerCount)
    (hw : Dense.boundedRow w a.size) (j : Nat) :
    (Dense.read (g.vjpWorkspace a w).2 j).tangent =
      Row.apply (fun k => (Expr.jet (fun i => (Dense.read a i).primal)
        (fun i => (Dense.read a i).tangent)
        ((Program.symbolic g.instructions.toList Expr.input k).deriveAt j)).2) (primalSeeds w) +
      Row.apply (fun k => Expr.eval (fun i => (Dense.read a i).primal)
        ((Program.symbolic g.instructions.toList Expr.input k).deriveAt j)) (tangentSeeds w) := by
  rw [Graph.vjpWorkspace_sound g a w hg ha hw j, weighted_tangent]
  congr 1
  · congr 1
    funext k
    rw [← HigherOrder.deriveAt_eval]
    exact congrArg Dual.tangent (Dual.eval_jet (R := R) ((Program.symbolic g.instructions.toList Expr.input k).deriveAt j) (fun i => (Dense.read a i).primal) (fun i => (Dense.read a i).tangent))
  · congr 1
    funext k
    rw [← HigherOrder.deriveAt_eval]
    simpa only [Expr.jet_primal] using congrArg Dual.primal (Dual.eval_jet (R := R) ((Program.symbolic g.instructions.toList Expr.input k).deriveAt j) (fun i => (Dense.read a i).primal) (fun i => (Dense.read a i).tangent))

/-- Masking a direction is equivalent to dropping its inactive coefficients.
Repeated occurrences remain present and are accumulated in their original order. -/
def mask (active : Nat → Bool) (x : Env R) : Env R :=
  fun i => if active i then x i else 0

def activeRow (active : Nat → Bool) (w : Row R) : Row R :=
  w.filter fun p => active p.1

theorem mask_inactive (active : Nat → Bool) (x : Env R) (i : Nat)
    (h : active i = false) : mask active x i = 0 := by simp [mask,h]

theorem mask_active (active : Nat → Bool) (x : Env R) (i : Nat)
    (h : active i = true) : mask active x i = x i := by simp [mask,h]

theorem mask_idempotent (active : Nat → Bool) (x : Env R) :
    mask active (mask active x) = mask active x := by
  funext i; cases h : active i <;> simp [mask,h]

theorem mask_pairing (active : Nat → Bool) (x : Env R) (w : Row R) :
    Row.apply (mask active x) w = Row.apply x (activeRow active w) := by
  induction w with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i,c⟩
    unfold activeRow at ih ⊢
    cases h : active i <;> simp [Row.apply, mask, h, ih] <;> grind

theorem mask_reverse_pairing (p : List (Local R)) (w : Row R)
    (active : Nat → Bool) (v : Env R) :
    Row.apply v (activeRow active (LinearPlan.reverse p w)) =
      Row.apply (LinearPlan.forward p (mask active v)) w := by
  rw [← mask_pairing, LinearPlan.reverse_sound]

end Weights

section Reductions
variable {R : Type} [Lean.Grind.CommRing R]

def sumR : List R → R
  | [] => 0
  | x :: xs => x + sumR xs

def productR : List R → R
  | [] => 1
  | x :: xs => x * productR xs

def productDirection : List (Dual R) → R
  | [] => 0
  | x :: xs => x.tangent * productR (xs.map Dual.primal) + x.primal * productDirection xs

theorem product_primal (xs : List (Dual R)) :
    (productR xs).primal = productR (xs.map Dual.primal) := by
  induction xs with
  | nil => change (Dual.ofNat (R := R) 1).primal = 1; simp [Dual.ofNat]; grind
  | cons x xs ih =>
    change (Dual.mul x (productR xs)).primal = _
    simp [Dual.mul, productR, ih]

theorem product_direction (xs : List (Dual R)) :
    (productR xs).tangent = productDirection xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (Dual.mul x (productR xs)).tangent = _
    simp [Dual.mul, productDirection, product_primal, ih]

theorem sum_primal (xs : List (Dual R)) :
    (sumR xs).primal = sumR (xs.map Dual.primal) := by
  induction xs with
  | nil => change (Dual.ofNat (R := R) 0).primal = 0; simp [Dual.ofNat]; grind
  | cons x xs ih =>
    change (Dual.add x (sumR xs)).primal = _
    simp [Dual.add, sumR, ih]

theorem sum_direction (xs : List (Dual R)) :
    (sumR xs).tangent = sumR (xs.map Dual.tangent) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (Dual.add x (sumR xs)).tangent = _
    simp [Dual.add, sumR, ih]

def prefixFrom (acc : R) : List R → List R
  | [] => []
  | x :: xs => (acc+x) :: prefixFrom (acc+x) xs

theorem prefix_length (acc : R) (xs : List R) : (prefixFrom acc xs).length = xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [prefixFrom, ih]

theorem prefix_append (acc : R) (xs ys : List R) :
    prefixFrom acc (xs ++ ys) = prefixFrom acc xs ++ prefixFrom (acc + sumR xs) ys := by
  induction xs generalizing acc with
  | nil =>
    have h : acc + 0 = acc := by grind
    simp [prefixFrom, sumR, h]
  | cons x xs ih =>
    simp only [List.cons_append, prefixFrom, ih, sumR]
    have h : acc + x + sumR xs = acc + (x + sumR xs) := by grind
    rw [h]

/-- Mean is a linear reduction for a fixed scalar reciprocal. The actual
integer conversion and rounded division need separate native certificates. -/
theorem scaled_sum_direction (xs : List (Dual R)) (scale : R) :
    (Dual.mul ⟨scale,0⟩ (sumR xs)).tangent = scale * sumR (xs.map Dual.tangent) := by
  simp [Dual.mul, sum_direction]; grind

/-- Directional numerator term for a centered-square variance reduction. -/
theorem centered_square_direction (x m : Dual R) :
    (Dual.mul (Dual.add x (Dual.neg m)) (Dual.add x (Dual.neg m))).tangent =
      (x.primal - m.primal) * (x.tangent - m.tangent) +
      (x.primal - m.primal) * (x.tangent - m.tangent) := by
  simp [Dual.mul, Dual.add, Dual.neg]; grind

end Reductions

section Layout

def cell (cols row col : Nat) : Nat := row * cols + col

theorem cell_bounds (rows cols row col : Nat) (hr : row < rows) (hc : col < cols) :
    cell cols row col < rows * cols := by
  unfold cell
  have h := Nat.mul_le_mul_right cols (show row + 1 ≤ rows by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

theorem row_disjoint (cols r s c d : Nat) (h : r < s) (hc : c < cols) :
    cell cols r c < cell cols s d := by
  unfold cell
  have h' := Nat.mul_le_mul_right cols (show r + 1 ≤ s by omega)
  rw [Nat.add_mul, Nat.one_mul] at h'
  omega

theorem cell_injective (cols r s c d : Nat) (hc : c < cols) (hd : d < cols)
    (h : cell cols r c = cell cols s d) : r = s ∧ c = d := by
  have hrs : r = s := by
    rcases Nat.lt_trichotomy r s with hlt | heq | hgt
    · have := row_disjoint cols r s c d hlt hc; omega
    · exact heq
    · have := row_disjoint cols s r d c hgt hd; omega
  subst s
  unfold cell at h
  exact ⟨rfl, by omega⟩

theorem vector_slot_bounds (rows cols c : Nat) (hc : c < cols) :
    rows * cols + c < rows * cols + cols := by omega

theorem matrix_vector_disjoint (rows cols row col c : Nat) (hr : row < rows)
    (hc : col < cols) : cell cols row col ≠ rows * cols + c := by
  have := cell_bounds rows cols row col hr hc
  omega

def perRow (cols : Nat) : Nat := cols + (cols - 1)
def rowOutput (inputs cols row : Nat) : Nat := inputs + (row + 1) * perRow cols - 1

theorem row_output_bounds (inputs rows cols row : Nat) (hc : 0 < cols) (hr : row < rows) :
    inputs ≤ rowOutput inputs cols row ∧ rowOutput inputs cols row < inputs + rows * perRow cols := by
  have hp : 0 < perRow cols := by unfold perRow; omega
  have hn : 0 < (row + 1) * perRow cols := Nat.mul_pos (by omega) hp
  have hb := Nat.mul_le_mul_right (perRow cols) (show row + 1 ≤ rows by omega)
  unfold rowOutput
  omega

theorem row_output_order (inputs cols r s : Nat) (hc : 0 < cols) (h : r < s) :
    rowOutput inputs cols r < rowOutput inputs cols s := by
  have hp : 0 < perRow cols := by unfold perRow; omega
  have hn : 0 < (r + 1) * perRow cols := Nat.mul_pos (by omega) hp
  have hb := Nat.mul_lt_mul_of_pos_right (show r + 1 < s + 1 by omega) hp
  unfold rowOutput
  omega

theorem reverse_step_bounds (inputs nodes k : Nat) (hk : k < nodes) :
    inputs + k < inputs + nodes := by omega

theorem reverse_target_earlier (inputs k target : Nat) (h : target < inputs + k) :
    ∀ q ≥ k, target < inputs + q := by intro q hq; omega

/-- Disjoint half-open physical spans cannot alias even when allocated in the
same arena. This is a reference lemma, not a proof of the free-list allocator. -/
theorem span_nonalias (a width b j k : Nat) (h : a + width ≤ b) (hj : j < width) :
    a + j ≠ b + k := by omega

end Layout
end AxiomAD.L4Campaign
