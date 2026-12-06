import AxiomAD.Graph

/-! Array-backed execution, with refinement proofs to the sparse operator model.
The fixed-size workspace is the prototype for a precompiled Rust backend. -/
namespace AxiomAD

namespace Dense
variable {R : Type} [Lean.Grind.CommRing R]

def read (a : Array R) : Env R := fun i => a.getD i 0

def put (a : Array R) (i : Nat) (v : R) : Array R :=
  if h : i < a.size then a.set i v h else a

omit [Lean.Grind.CommRing R] in
@[simp] theorem size_put (a : Array R) (i : Nat) (v : R) : (put a i v).size = a.size := by
  unfold put; split <;> simp

theorem read_put (a : Array R) (i : Nat) (v : R) (h : i < a.size) :
    read (put a i v) = write (read a) i v := by
  funext j
  simp only [put, dite_eq_left h, read, Array.getD_eq_getD_getElem?, Array.getElem?_set h, write]
  by_cases e : i = j
  · subst j; simp
  · simp [e, Ne.symm e]

@[simp] theorem read_zero (n : Nat) (j : Nat) : read (Array.replicate n (0 : R)) j = 0 := by
  simp only [read, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

def delta (j : Nat) : Env R := fun i => if i = j then 1 else 0

def coefficient (r : Row R) (j : Nat) : R := Row.apply (delta j) r

def boundedRow (r : Row R) (n : Nat) : Prop := ∀ p ∈ r, p.1 < n

def scatter (a : Array R) : Row R → Array R
  | [] => a
  | (i,c) :: rest => scatter (put a i (read a i + c)) rest

@[simp] theorem size_scatter (a : Array R) (r : Row R) : (scatter a r).size = a.size := by
  induction r generalizing a with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨i,c⟩; simp [scatter, ih]

theorem read_scatter (a : Array R) (r : Row R) (h : boundedRow r a.size) (j : Nat) :
    read (scatter a r) j = read a j + coefficient r j := by
  induction r generalizing a with
  | nil => simp [scatter, coefficient, Row.apply]; grind
  | cons p rest ih =>
    rcases p with ⟨i,c⟩
    have hi : i < a.size := h (i,c) (by simp)
    have ht : boundedRow rest (put a i (read a i+c)).size := by
      intro p hp; rw [size_put]; exact h p (by simp [hp])
    simp only [scatter, ih _ ht, read_put _ _ _ hi, coefficient, Row.apply, write, delta]
    by_cases e : i = j
    · subst j; simp; grind
    · simp [e, Ne.symm e]; grind

theorem bounded_scale (a : R) (r : Row R) (n : Nat) (h : boundedRow r n) :
    boundedRow (Row.scale a r) n := by
  induction r with
  | nil => simp [Row.scale, boundedRow]
  | cons p rest ih =>
    rcases p with ⟨i,c⟩
    intro q hq
    simp [Row.scale] at hq
    rcases hq with e | e
    · subst q; exact h (i,c) (by simp)
    · exact ih (fun p hp => h p (by simp [hp])) q e

theorem apply_update_delta (w : Row R) (k j : Nat) (b : R) :
    Row.apply (write (delta j) k b) w =
      (if j = k then 0 else coefficient w j) + coefficient w k * b := by
  induction w with
  | nil => simp [Row.apply, coefficient]; grind
  | cons p rest ih =>
    rcases p with ⟨i,a⟩
    simp only [Row.apply, coefficient, ih, write, delta]
    by_cases hk : j = k
    · subst j; by_cases hi : i = k <;> simp [hi] <;> grind
    · by_cases hi : i = k <;> by_cases hj : i = j <;> simp_all <;> grind

/-- Coefficients after one elimination, expressed as a clear plus scatter. -/
theorem coeff_pullback (s : Local R) (w : Row R) (j : Nat) :
    coefficient (s.pullback w) j =
      (if j = s.target then 0 else coefficient w j) +
        coefficient w s.target * coefficient s.row j := by
  unfold coefficient
  rw [Local.pullback, Row.apply_coalesce, Row.apply_substitute, apply_update_delta]
  rfl

def pullback (s : Local R) (a : Array R) : Array R :=
  let w := read a s.target
  scatter (put a s.target 0) (Row.scale w s.row)

@[simp] theorem size_pullback (s : Local R) (a : Array R) : (pullback s a).size = a.size := by
  simp [pullback]

def represents (a : Array R) (r : Row R) : Prop := ∀ j, read a j = coefficient r j

theorem pullback_refines (s : Local R) (a : Array R) (w : Row R)
    (ha : represents a w) (ht : s.target < a.size) (hr : boundedRow s.row a.size) :
    represents (pullback s a) (s.pullback w) := by
  intro j
  have hb : boundedRow (Row.scale (read a s.target) s.row) (put a s.target 0).size := by
    rw [size_put]; exact bounded_scale _ _ _ hr
  simp only [pullback, read_scatter _ _ hb, read_put _ _ _ ht, write, coeff_pullback]
  unfold coefficient
  rw [Row.apply_scale]
  change (if j = s.target then 0 else read a j) + read a s.target * coefficient s.row j = _
  rw [ha j, ha s.target]
  rfl

def boundedLocal (s : Local R) (n : Nat) : Prop := s.target < n ∧ boundedRow s.row n

/-- Tail-recursive reverse traversal. Only scalar adjoints and local rows are
stored, never a dense Jacobian. -/
def reverse (p : List (Local R)) (a : Array R) : Array R :=
  p.reverse.foldl (fun a s => pullback s a) a

theorem reverse_cons (s : Local R) (p : List (Local R)) (a : Array R) :
    reverse (s :: p) a = pullback s (reverse p a) := by
  simp [reverse, List.reverse_cons, List.foldl_append]

@[simp] theorem size_reverse (p : List (Local R)) (a : Array R) : (reverse p a).size = a.size := by
  induction p with
  | nil => rfl
  | cons s p ih => simp [reverse_cons, ih]

theorem reverse_refines (p : List (Local R)) (a : Array R) (w : Row R)
    (ha : represents a w) (h : ∀ s ∈ p, boundedLocal s a.size) :
    represents (reverse p a) (LinearPlan.reverse p w) := by
  induction p with
  | nil => exact ha
  | cons s rest ih =>
    rw [reverse_cons, LinearPlan.reverse]
    have hs := h s (by simp)
    have hb := ih (fun s hs => h s (by simp [hs]))
    apply pullback_refines s _ _ hb
    · simpa using hs.1
    · simpa using hs.2

/-- Initialize a dense output seed from arbitrary (possibly repeated) weights. -/
def seed (n : Nat) (w : Row R) : Array R := scatter (Array.replicate n 0) w

@[simp] theorem size_seed (n : Nat) (w : Row R) : (seed n w).size = n := by simp [seed]

theorem seed_refines (n : Nat) (w : Row R) (h : boundedRow w n) : represents (seed n w) w := by
  intro j
  have h' : boundedRow w (Array.replicate n (0 : R)).size := by simpa using h
  simp only [seed, read_scatter _ _ h', read_zero]
  grind

/-- Recursive specification of the iterative trace; used in refinement. -/
def traceRec : List Instr → Array R → Array R × List (Local R)
  | [], a => (a,[])
  | i :: rest, a =>
    let (b, p) := traceRec rest (put a i.target (i.op.eval (read a)))
    (b, i.linearize (read a) :: p)

@[simp] theorem size_traceRec (p : List Instr) (a : Array R) : (traceRec p a).1.size = a.size := by
  induction p generalizing a <;> simp_all [traceRec]

theorem traceRec_refines (p : List Instr) (a : Array R)
    (h : ∀ i ∈ p, i.target < a.size) :
    (read (traceRec p a).1, (traceRec p a).2) = Program.trace p (read a) := by
  induction p generalizing a with
  | nil => rfl
  | cons i rest ih =>
    have hi := h i (by simp)
    let b := put a i.target (i.op.eval (read a))
    have hb : ∀ j ∈ rest, j.target < b.size := by
      intro j hj; simpa [b] using h j (by simp [hj])
    have hr := ih b hb
    have he : read b = i.eval (read a) := read_put _ _ _ hi
    simp only [traceRec, Program.trace]
    change (read (traceRec rest b).1, i.linearize (read a) :: (traceRec rest b).2) = _
    rw [← he, ← hr]

/-- Tail-recursive forward array execution, with local derivatives stored once. -/
def traceAux : List Instr → Array R → List (Local R) → Array R × List (Local R)
  | [], a, rev => (a, rev.reverse)
  | i :: rest, a, rev =>
    let row := i.linearize (read a)
    let value := i.op.eval (read a)
    traceAux rest (put a i.target value) (row :: rev)

def trace (p : List Instr) (a : Array R) : Array R × List (Local R) := traceAux p a []

theorem traceAux_eq (p : List Instr) (a : Array R) (rev : List (Local R)) :
    traceAux p a rev = ((traceRec p a).1, rev.reverse ++ (traceRec p a).2) := by
  induction p generalizing a rev with
  | nil => simp [traceAux, traceRec]
  | cons i rest ih => simp [traceAux, traceRec, ih, List.reverse_cons, List.append_assoc]

theorem trace_eq (p : List Instr) (a : Array R) : trace p a = traceRec p a := by
  simp [trace, traceAux_eq]

@[simp] theorem size_trace (p : List Instr) (a : Array R) : (trace p a).1.size = a.size := by
  simp [trace_eq]

theorem trace_refines (p : List Instr) (a : Array R)
    (h : ∀ i ∈ p, i.target < a.size) :
    (read (trace p a).1, (trace p a).2) = Program.trace p (read a) := by
  rw [trace_eq, traceRec_refines p a h]


end Dense
end AxiomAD
