import RoundedLocalExtraction
import NativeRoundedFmaSqrt

/-! Native local interval jets: all nine scalar SSA instructions. The real
    reference formulas are independent of the native intermediate evaluation
    order. An accepted local result must enclose all components, with one
    ordered coefficient pair per operand occurrence (including aliases). -/
namespace AxiomADResearch.NativeRoundedLocal
open Aeneas Aeneas.Std Result native_guards
open RoundedWordOrder NativeRoundedNumericalBounds NativeRoundedAddSub NativeRoundedMul
open NativeRoundedDiv NativeRoundedFmaSqrt
open NativeRoundedBoundsProof (valid)
open exact_ssa_extended (Instruction)
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

abbrev Bounded := rounded_ssa.BoundedWord
abbrev Pair := Bounded × Bounded
abbrev RealPair := ℝ × ℝ
abbrev RealEdge := Nat × RealPair

def wordMatches (b : Bounded) (x : ℝ) : Prop := valid b ∧ encloses b x

def pairMatches (b : Pair) (x : RealPair) : Prop :=
  wordMatches b.1 x.1 ∧ wordMatches b.2 x.2

def traceMatches (tr : Slice Pair) (xs : Nat → RealPair) : Prop :=
  ∀ (i : Nat) (h : i < tr.val.length), pairMatches tr.val[i] (xs i)

def edgeMatches (e : rounded_ssa.Edge) (r : RealEdge) : Prop :=
  e.target.val = r.1 ∧ pairMatches e.coefficient r.2

/-- The second and third slots cannot be silently omitted or permuted.
    Repeated operand indices are intentionally kept as separate occurrences. -/
def edgesMatch (e : rounded_ssa.Edges) (r : List RealEdge) : Prop :=
  match e.second, e.third, r with
  | none, none, [a] => edgeMatches e.first a
  | some b, none, [a,b'] => edgeMatches e.first a ∧ edgeMatches b b'
  | some b, some c, [a,b',c'] => edgeMatches e.first a ∧ edgeMatches b b' ∧ edgeMatches c c'
  | _, _, _ => False

noncomputable def realPair (n : Instruction) (xs : Nat → RealPair) : RealPair :=
  match n with
  | .Add l r => ((xs l.val).1 + (xs r.val).1, (xs l.val).2 + (xs r.val).2)
  | .Sub l r => ((xs l.val).1 - (xs r.val).1, (xs l.val).2 - (xs r.val).2)
  | .Mul l r => ((xs l.val).1 * (xs r.val).1,
      (xs l.val).2 * (xs r.val).1 + (xs l.val).1 * (xs r.val).2)
  | .Neg i => (-(xs i.val).1, -(xs i.val).2)
  | .Square i => ((xs i.val).1 ^ 2, 2 * (xs i.val).1 * (xs i.val).2)
  | .Reciprocal i => (1 / (xs i.val).1, -(xs i.val).2 / (xs i.val).1 ^ 2)
  | .Div l r => ((xs l.val).1 / (xs r.val).1,
      ((xs l.val).2 * (xs r.val).1 - (xs l.val).1 * (xs r.val).2) / (xs r.val).1 ^ 2)
  | .Fma l r t => ((xs l.val).1 * (xs r.val).1 + (xs t.val).1,
      (xs l.val).2 * (xs r.val).1 + (xs l.val).1 * (xs r.val).2 + (xs t.val).2)
  | .Sqrt i => (Real.sqrt (xs i.val).1, (xs i.val).2 / (2 * Real.sqrt (xs i.val).1))

noncomputable def realEdges (n : Instruction) (xs : Nat → RealPair) : List RealEdge :=
  match n with
  | .Add l r => [(l.val,(1,0)),(r.val,(1,0))]
  | .Sub l r => [(l.val,(1,0)),(r.val,(-1,0))]
  | .Mul l r => [(l.val,xs r.val),(r.val,xs l.val)]
  | .Neg i => [(i.val,(-1,0))]
  | .Square i => [(i.val,(2 * (xs i.val).1,2 * (xs i.val).2))]
  | .Reciprocal i => [(i.val,(-1 / (xs i.val).1 ^ 2,2 * (xs i.val).2 / (xs i.val).1 ^ 3))]
  | .Div l r => [(l.val,(1 / (xs r.val).1,-(xs r.val).2 / (xs r.val).1 ^ 2)),
      (r.val,(-(xs l.val).1 / (xs r.val).1 ^ 2,
        2 * (xs l.val).1 * (xs r.val).2 / (xs r.val).1 ^ 3 - (xs l.val).2 / (xs r.val).1 ^ 2))]
  | .Fma l r t => [(l.val,xs r.val),(r.val,xs l.val),(t.val,(1,0))]
  | .Sqrt i => [(i.val,(1 / (2 * Real.sqrt (xs i.val).1),
      -(xs i.val).2 / (4 * (Real.sqrt (xs i.val).1)^3)))]

def domain (n : Instruction) (xs : Nat → RealPair) : Prop :=
  match n with
  | .Reciprocal i => (xs i.val).1 ≠ 0
  | .Div _ r => (xs r.val).1 ≠ 0
  | .Sqrt i => 0 < (xs i.val).1
  | _ => True

def indices (n : Instruction) : List Nat :=
  match n with
  | .Add l r | .Sub l r | .Mul l r | .Div l r => [l.val,r.val]
  | .Neg i | .Square i | .Reciprocal i | .Sqrt i => [i.val]
  | .Fma l r t => [l.val,r.val,t.val]

def localMatches (tr : Slice Pair) (n : Instruction) (xs : Nat → RealPair) (z : rounded_ssa.Local) : Prop :=
  (∀ i ∈ indices n, i < tr.val.length) ∧
  (traceMatches tr xs → domain n xs ∧ pairMatches z.pair (realPair n xs) ∧ edgesMatch z.edges (realEdges n xs))

/-- A success-only postcondition permits intentional fail-closed rejection,
    but WP still rules out native failure/panic in the extracted model. -/
def success {α : Type} (r : Option α) (p : α → Prop) : Prop :=
  ∀ v, r = some v → p v

theorem bind_some {α β : Type} {m : Result (Option α)} {k : α → Result (Option β)}
    {p : α → Prop} {q : β → Prop} (hm : m ⦃ r => success r p ⦄)
    (hk : ∀ a, p a → k a ⦃ r => success r q ⦄) :
    (do let r ← m; match r with | none => ok none | some a => k a) ⦃ r => success r q ⦄ := by
  apply WP.spec_bind hm
  intro r hr
  cases r with
  | none => exact (WP.spec_ok _).mpr (by intro a ha; contradiction)
  | some a => exact hk a (hr a rfl)

/-- A fixed finite word denotes a degenerate real interval. -/
theorem constant_matches (w : U64) (hf : finite w.bv) :
    rounded_ssa.constant w ⦃ b => wordMatches b (realValue w.bv) ⦄ := by
  unfold rounded_ssa.constant
  apply (WP.spec_ok _).mpr
  exact ⟨⟨hf,hf,hf,le_rfl,le_rfl⟩,le_rfl,le_rfl⟩

theorem zero_value : realValue (0#u64).bv = 0 := by
  have hr : rank (0#u64).bv = 0 := by decide
  change realAtRank (rank (0#u64).bv) = 0
  rw [hr,realAtRank_zero]

theorem two_value : realValue rounded_ssa.TWO.bv = 2 := by
  have hr : rank rounded_ssa.TWO.bv = (4611686018427387904 : Nat) := by rw [rounded_ssa.TWO]; decide
  change realAtRank (rank rounded_ssa.TWO.bv) = 2
  rw [hr,NativeRoundedNumericalBounds.realAtRank_nat]
  have h : RoundedEndpointValues.units 4611686018427387904 = 2^1075 := by decide
  rw [h,Nat.cast_pow,Nat.cast_ofNat]
  unfold NativeRoundedNumericalBounds.scale
  rw [show (1075:Nat) = 1074+1 by decide,pow_succ]
  exact mul_div_cancel_left₀ 2 (by positivity)

theorem half_value : realValue rounded_ssa.HALF.bv = (1:ℝ)/2 := by
  have hr : rank rounded_ssa.HALF.bv = (4602678819172646912 : Nat) := by rw [rounded_ssa.HALF]; decide
  change realAtRank (rank rounded_ssa.HALF.bv) = (1:ℝ)/2
  rw [hr,NativeRoundedNumericalBounds.realAtRank_nat]
  have h : RoundedEndpointValues.units 4602678819172646912 = 2^1073 := by decide
  rw [h,Nat.cast_pow,Nat.cast_ofNat]
  unfold NativeRoundedNumericalBounds.scale
  have hp : (2:ℝ)^1074 = (2:ℝ)^1073 * 2 := pow_succ 2 1073
  rw [hp,div_mul_eq_div_div, div_self (by positivity)]

theorem constant_zero : rounded_ssa.constant 0#u64 ⦃ b => wordMatches b 0 ⦄ := by
  simpa only [zero_value] using constant_matches 0#u64 (by decide)

theorem constant_one : rounded_ssa.constant rounded_ssa.ONE ⦃ b => wordMatches b 1 ⦄ := by
  simpa only [one_value] using constant_matches rounded_ssa.ONE (by rw [rounded_ssa.ONE]; decide)

theorem constant_two : rounded_ssa.constant rounded_ssa.TWO ⦃ b => wordMatches b 2 ⦄ := by
  simpa only [two_value] using constant_matches rounded_ssa.TWO (by rw [rounded_ssa.TWO]; decide)

theorem constant_half : rounded_ssa.constant rounded_ssa.HALF ⦃ b => wordMatches b (1/2) ⦄ := by
  simpa only [half_value] using constant_matches rounded_ssa.HALF (by rw [rounded_ssa.HALF]; decide)

/-! Conditional relational forms of the already locked numerical theorems.
    The common proposition C allows the trace relation to stay inside the
    final native postcondition instead of becoming an unchecked premise. -/
theorem add_matches {C : Prop} {a b : Bounded} {x y : ℝ}
    (ha : C → wordMatches a x) (hb : C → wordMatches b y) :
    rounded_ssa.BoundedWord.add a b ⦃ r => success r (fun c => C → wordMatches c (x+y)) ⦄ := by
  apply WP.spec_mono (add_numerical a b)
  intro r hr c hc h
  exact ⟨(hr c hc).1,(hr c hc).2 x y (ha h).2 (hb h).2⟩

theorem sub_matches {C : Prop} {a b : Bounded} {x y : ℝ}
    (ha : C → wordMatches a x) (hb : C → wordMatches b y) :
    rounded_ssa.BoundedWord.sub a b ⦃ r => success r (fun c => C → wordMatches c (x-y)) ⦄ := by
  apply WP.spec_mono (sub_numerical a b)
  intro r hr c hc h
  exact ⟨(hr c hc).1,(hr c hc).2 x y (ha h).2 (hb h).2⟩

theorem mul_matches {C : Prop} {a b : Bounded} {x y : ℝ}
    (ha : C → wordMatches a x) (hb : C → wordMatches b y) :
    rounded_ssa.BoundedWord.mul a b ⦃ r => success r (fun c => C → wordMatches c (x*y)) ⦄ := by
  apply WP.spec_mono (mul_numerical a b)
  intro r hr c hc h
  exact ⟨(hr c hc).1,(hr c hc).2 x y (ha h).2 (hb h).2⟩

theorem div_matches {C : Prop} {a b : Bounded} {x y : ℝ}
    (ha : C → wordMatches a x) (hb : C → wordMatches b y) :
    rounded_ssa.BoundedWord.div a b ⦃ r => success r (fun c => C → y ≠ 0 ∧ wordMatches c (x/y)) ⦄ := by
  apply WP.spec_mono (div_numerical a b)
  intro r hr c hc h
  obtain ⟨hv,_,he⟩ := hr.2 c hc
  exact ⟨(he x y (ha h).2 (hb h).2).1,hv,(he x y (ha h).2 (hb h).2).2⟩

theorem sqrt_matches {C : Prop} {a : Bounded} {x : ℝ}
    (ha : C → wordMatches a x) :
    rounded_ssa.BoundedWord.sqrt a ⦃ r => success r (fun c => C → 0 < x ∧ wordMatches c (Real.sqrt x)) ⦄ := by
  apply WP.spec_mono (sqrt_numerical a)
  intro r hr c hc h
  obtain ⟨hv,_,he⟩ := hr.2 c hc
  exact ⟨(he x (ha h).2).1,hv,(he x (ha h).2).2⟩

theorem fma_matches {C : Prop} {a b c : Bounded} {x y z : ℝ}
    (ha : C → wordMatches a x) (hb : C → wordMatches b y) (hc : C → wordMatches c z) :
    rounded_ssa.BoundedWord.fma a b c ⦃ r => success r (fun d => C → wordMatches d (x*y+z)) ⦄ := by
  apply WP.spec_mono (fma_numerical a b c)
  intro r hr d hd h
  exact ⟨(hr d hd).1,(hr d hd).2 x y z (ha h).2 (hb h).2 (hc h).2⟩

theorem neg_matches {C : Prop} {a : Bounded} {x : ℝ} (ha : C → wordMatches a x) :
    rounded_ssa.BoundedWord.neg a ⦃ b => C → wordMatches b (-x) ⦄ := by
  apply WP.spec_mono (neg_numerical a)
  intro b hb h
  exact ⟨hb.1.mpr (ha h).1,(hb.2.2.2.2 x).mpr (ha h).2⟩

theorem pair_add_matches {C : Prop} {a b : Pair} {x y : RealPair}
    (ha : C → pairMatches a x) (hb : C → pairMatches b y) :
    rounded_ssa.pair_add a b ⦃ r => success r (fun c => C → pairMatches c (x.1+y.1,x.2+y.2)) ⦄ := by
  rcases a with ⟨a,da⟩; rcases b with ⟨b,db⟩
  unfold rounded_ssa.pair_add
  try dsimp only
  apply WP.spec_bind (add_matches (fun h => (ha h).1) (fun h => (hb h).1))
  intro rr hr
  cases rr
  · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
  rename_i c
  have hc := hr c rfl
  clear hr
  try dsimp only
  apply WP.spec_bind (add_matches (fun h => (ha h).2) (fun h => (hb h).2))
  intro rr hr
  cases rr
  · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
  rename_i dc
  have hdc := hr dc rfl
  clear hr
  try dsimp only
  exact (WP.spec_ok _).mpr (by intro v hv h; cases hv; exact ⟨hc h,hdc h⟩)

theorem pair_mul_matches {C : Prop} {a b : Pair} {x y : RealPair}
    (ha : C → pairMatches a x) (hb : C → pairMatches b y) :
    rounded_ssa.pair_mul a b ⦃ r => success r (fun c => C → pairMatches c (x.1*y.1,x.2*y.1+x.1*y.2)) ⦄ := by
  rcases a with ⟨a,da⟩; rcases b with ⟨b,db⟩
  unfold rounded_ssa.pair_mul
  try dsimp only
  apply WP.spec_bind (mul_matches (fun h => (ha h).1) (fun h => (hb h).1))
  intro rr hr
  cases rr
  · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
  rename_i c
  have hc := hr c rfl
  clear hr
  try dsimp only
  apply WP.spec_bind (mul_matches (fun h => (ha h).2) (fun h => (hb h).1))
  intro rr hr
  cases rr
  · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
  rename_i u
  have hu := hr u rfl
  clear hr
  try dsimp only
  apply WP.spec_bind (mul_matches (fun h => (ha h).1) (fun h => (hb h).2))
  intro rr hr
  cases rr
  · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
  rename_i v
  have hv := hr v rfl
  clear hr
  try dsimp only
  apply WP.spec_bind (add_matches hu hv)
  intro rr hr
  cases rr
  · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
  rename_i dc
  have hdc := hr dc rfl
  clear hr
  try dsimp only
  exact (WP.spec_ok _).mpr (by intro z hz h; cases hz; exact ⟨hc h,hdc h⟩)

theorem get_matches (tr : Slice Pair) (i : Usize) (xs : Nat → RealPair) :
    rounded_ssa.get tr i ⦃ r => success r (fun p => i.val < tr.val.length ∧
        (traceMatches tr xs → pairMatches p (xs i.val))) ⦄ := by
  unfold rounded_ssa.get
  try dsimp only
  split
  next hi =>
    have hb : i.val < tr.val.length := by scalar_tac
    apply WP.spec_bind (Slice.index_usize_spec tr i hb)
    intro p hp
    subst p
    exact (WP.spec_ok _).mpr (by intro v hv; cases hv; exact ⟨hb,fun ht => ht i.val hb⟩)
  next _ => exact (WP.spec_ok _).mpr (by intro v hv; contradiction)

/-- The actual native local dispatcher returns valid enclosures of the
    independently specified real jet and the exact ordered edge list.
    No caller assumption about admission, domain, or input indices is needed;
    numerical interpretation is conditional on the trace relation. -/
theorem local_numerical (tr : Slice Pair) (n : Instruction) (xs : Nat → RealPair) :
    rounded_ssa.local tr n ⦃ r => success r (localMatches tr n xs) ⦄ := by
  unfold rounded_ssa.local
  apply WP.spec_bind constant_one
  intro one hone
  apply WP.spec_bind constant_two
  intro two htwo
  apply WP.spec_bind constant_half
  intro half hhalf
  apply WP.spec_bind constant_zero
  intro zero hzero
  let C := traceMatches tr xs
  have h1 : C → wordMatches one 1 := fun _ => hone
  have h2 : C → wordMatches two 2 := fun _ => htwo
  have hh : C → wordMatches half (1/2) := fun _ => hhalf
  cases n with
  | Add l r =>
    apply WP.spec_bind (get_matches tr l xs)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i a
    have ha := hr a rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (get_matches tr r xs)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i b
    have hb := hr b rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (pair_add_matches ha.2 hb.2)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i p
    have hp := hr p rfl
    clear hr
    try dsimp only
    unfold rounded_ssa.binary
    apply (WP.spec_ok _).mpr
    intro z hz; cases hz
    refine ⟨?_,?_⟩
    · simp [indices,ha.1,hb.1]
    · intro ht
      exact ⟨True.intro,hp ht,⟨rfl,hone,hzero⟩,⟨rfl,hone,hzero⟩⟩
  | Sub l r =>
    apply WP.spec_bind (get_matches tr l xs)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i a
    have ha := hr a rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (get_matches tr r xs)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i b
    have hb := hr b rfl
    clear hr
    try dsimp only
    rcases a with ⟨a,da⟩; rcases b with ⟨b,db⟩
    try dsimp only
    apply WP.spec_bind (sub_matches (fun h => (ha.2 h).1) (fun h => (hb.2 h).1))
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i p
    have hp := hr p rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (sub_matches (fun h => (ha.2 h).2) (fun h => (hb.2 h).2))
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i dp
    have hdp := hr dp rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (neg_matches h1)
    intro m hm
    unfold rounded_ssa.binary
    apply (WP.spec_ok _).mpr
    intro z hz; cases hz
    refine ⟨?_,?_⟩
    · simp [indices,ha.1,hb.1]
    · intro ht
      exact ⟨True.intro,⟨hp ht,hdp ht⟩,⟨rfl,hone,hzero⟩,⟨rfl,hm ht,hzero⟩⟩
  | Mul l r =>
    apply WP.spec_bind (get_matches tr l xs)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i a
    have ha := hr a rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (get_matches tr r xs)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i b
    have hb := hr b rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (pair_mul_matches ha.2 hb.2)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i p
    have hp := hr p rfl
    clear hr
    try dsimp only
    unfold rounded_ssa.binary
    apply (WP.spec_ok _).mpr
    intro z hz; cases hz
    refine ⟨?_,?_⟩
    · simp [indices,ha.1,hb.1]
    · intro ht
      exact ⟨True.intro,hp ht,⟨rfl,hb.2 ht⟩,⟨rfl,ha.2 ht⟩⟩
  | Neg i =>
    apply WP.spec_bind (get_matches tr i xs)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i a
    have ha := hr a rfl
    clear hr
    try dsimp only
    rcases a with ⟨a,da⟩
    try dsimp only
    apply WP.spec_bind (neg_matches (fun h => (ha.2 h).1))
    intro p hp
    apply WP.spec_bind (neg_matches (fun h => (ha.2 h).2))
    intro dp hdp
    apply WP.spec_bind (neg_matches h1)
    intro m hm
    unfold rounded_ssa.unary
    apply (WP.spec_ok _).mpr
    intro z hz; cases hz
    refine ⟨?_,?_⟩
    · simp [indices,ha.1]
    · intro ht
      exact ⟨True.intro,⟨hp ht,hdp ht⟩,rfl,hm ht,hzero⟩
  | Square i =>
    apply WP.spec_bind (get_matches tr i xs)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i a
    have ha := hr a rfl
    clear hr
    try dsimp only
    rcases a with ⟨a,da⟩
    try dsimp only
    have hv : C → wordMatches a (xs i.val).1 := fun h => (ha.2 h).1
    have hd : C → wordMatches da (xs i.val).2 := fun h => (ha.2 h).2
    apply WP.spec_bind (mul_matches h2 hv)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i g
    have hg := hr g rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (mul_matches hv hv)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i p
    have hp := hr p rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (mul_matches hg hd)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i dp
    have hdp := hr dp rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (mul_matches h2 hd)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i dg
    have hdg := hr dg rfl
    clear hr
    try dsimp only
    unfold rounded_ssa.unary
    apply (WP.spec_ok _).mpr
    intro z hz; cases hz
    refine ⟨?_,?_⟩
    · simp [indices,ha.1]
    · intro ht
      exact ⟨True.intro,⟨by simpa only [realPair,pow_two] using hp ht,hdp ht⟩,rfl,hg ht,hdg ht⟩
  | Reciprocal i =>
    apply WP.spec_bind (get_matches tr i xs)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i a
    have ha := hr a rfl
    clear hr
    try dsimp only
    rcases a with ⟨a,da⟩
    try dsimp only
    have hv : C → wordMatches a (xs i.val).1 := fun h => (ha.2 h).1
    have hd : C → wordMatches da (xs i.val).2 := fun h => (ha.2 h).2
    apply WP.spec_bind (div_matches h1 hv)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i q
    have hq := hr q rfl
    clear hr
    try dsimp only
    have hqv := fun h : C => (hq h).2
    apply WP.spec_bind (mul_matches hqv hqv)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i qsq
    have hqsq := hr qsq rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (neg_matches hqsq)
    intro g hg
    apply WP.spec_bind (mul_matches h2 hqv)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i q2
    have hq2 := hr q2 rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (mul_matches hq2 hqv)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i q3
    have hq3 := hr q3 rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (mul_matches hq3 hqv)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i q4
    have hq4 := hr q4 rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (mul_matches hq4 hd)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i dg
    have hdg := hr dg rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (mul_matches hg hd)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i dq
    have hdq := hr dq rfl
    clear hr
    try dsimp only
    unfold rounded_ssa.unary
    apply (WP.spec_ok _).mpr
    intro z hz; cases hz
    refine ⟨?_,?_⟩
    · simp [indices,ha.1]
    · intro ht
      have hn := (hq ht).1
      have hg' : wordMatches g (-1 / (xs i.val).1 ^ 2) := by
        convert hg ht using 1 <;> field_simp [hn]
      have hdg' : wordMatches dg (2 * (xs i.val).2 / (xs i.val).1 ^ 3) := by
        convert hdg ht using 1 <;> field_simp [hn]
      have hdq' : wordMatches dq (-(xs i.val).2 / (xs i.val).1 ^ 2) := by
        convert hdq ht using 1 <;> field_simp [hn]
      exact ⟨hn,⟨hqv ht,hdq'⟩,rfl,hg',hdg'⟩
  | Div l r =>
    apply WP.spec_bind (get_matches tr l xs)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i a
    have ha := hr a rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (get_matches tr r xs)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i b
    have hb := hr b rfl
    clear hr
    try dsimp only
    rcases a with ⟨a,da⟩; rcases b with ⟨b,db⟩
    try dsimp only
    have ha' : C → wordMatches a (xs l.val).1 := fun h => (ha.2 h).1
    have hda : C → wordMatches da (xs l.val).2 := fun h => (ha.2 h).2
    have hb' : C → wordMatches b (xs r.val).1 := fun h => (hb.2 h).1
    have hdb : C → wordMatches db (xs r.val).2 := fun h => (hb.2 h).2
    apply WP.spec_bind (div_matches ha' hb')
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i q
    have hq := hr q rfl
    clear hr
    try dsimp only
    have hqv := fun h : C => (hq h).2
    apply WP.spec_bind (div_matches h1 hb')
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i ga
    have hga := hr ga rfl
    clear hr
    try dsimp only
    have hgav := fun h : C => (hga h).2
    apply WP.spec_bind (mul_matches hqv hgav)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i t
    have htmp := hr t rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (neg_matches htmp)
    intro gb hgb
    apply WP.spec_bind (mul_matches hgav hda)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i u
    have hu := hr u rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (mul_matches hgb hdb)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i v
    have hv := hr v rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (add_matches hu hv)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i dq
    have hdq := hr dq rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (mul_matches hgav hgav)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i sq
    have hsq := hr sq rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (mul_matches hsq hdb)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i t2
    have ht2 := hr t2 rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (neg_matches ht2)
    intro dga hdga
    apply WP.spec_bind (mul_matches hdq hgav)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i u2
    have hu2 := hr u2 rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (mul_matches hqv hdga)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i v2
    have hv2 := hr v2 rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (add_matches hu2 hv2)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i tmp
    have htmp2 := hr tmp rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (neg_matches htmp2)
    intro dgb hdgb
    unfold rounded_ssa.binary
    apply (WP.spec_ok _).mpr
    intro z hz; cases hz
    refine ⟨?_,?_⟩
    · simp [indices,ha.1,hb.1]
    · intro ht
      have hn := (hq ht).1
      have hgb' : wordMatches gb (-(xs l.val).1 / (xs r.val).1 ^ 2) := by
        convert hgb ht using 1 <;> field_simp [hn]
      have hdga' : wordMatches dga (-(xs r.val).2 / (xs r.val).1 ^ 2) := by
        convert hdga ht using 1 <;> field_simp [hn]
      have hdq' : wordMatches dq (((xs l.val).2*(xs r.val).1-(xs l.val).1*(xs r.val).2)/(xs r.val).1^2) := by
        convert hdq ht using 1 <;> field_simp [hn] <;> ring
      have hdgb' : wordMatches dgb (2*(xs l.val).1*(xs r.val).2/(xs r.val).1^3-(xs l.val).2/(xs r.val).1^2) := by
        convert hdgb ht using 1 <;> field_simp [hn] <;> ring
      exact ⟨hn,⟨hqv ht,hdq'⟩,⟨rfl,hgav ht,hdga'⟩,⟨rfl,hgb',hdgb'⟩⟩
  | Fma l r t =>
    apply WP.spec_bind (get_matches tr l xs)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i a
    have ha := hr a rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (get_matches tr r xs)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i b
    have hb := hr b rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (get_matches tr t xs)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i c
    have hc := hr c rfl
    clear hr
    try dsimp only
    rcases a with ⟨a,da⟩; rcases b with ⟨b,db⟩; rcases c with ⟨c,dc⟩
    try dsimp only
    apply WP.spec_bind (fma_matches (fun h => (ha.2 h).1) (fun h => (hb.2 h).1) (fun h => (hc.2 h).1))
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i p
    have hp := hr p rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (mul_matches (fun h => (ha.2 h).2) (fun h => (hb.2 h).1))
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i u
    have hu := hr u rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (mul_matches (fun h => (ha.2 h).1) (fun h => (hb.2 h).2))
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i v
    have hv := hr v rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (add_matches hu hv)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i s
    have hs := hr s rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (add_matches hs (fun h => (hc.2 h).2))
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i dp
    have hdp := hr dp rfl
    clear hr
    try dsimp only
    apply (WP.spec_ok _).mpr
    intro z hz; cases hz
    refine ⟨?_,?_⟩
    · simp [indices,ha.1,hb.1,hc.1]
    · intro ht
      exact ⟨True.intro,⟨hp ht,hdp ht⟩,⟨rfl,hb.2 ht⟩,⟨rfl,ha.2 ht⟩,⟨rfl,hone,hzero⟩⟩
  | Sqrt i =>
    apply WP.spec_bind (get_matches tr i xs)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i a
    have ha := hr a rfl
    clear hr
    try dsimp only
    rcases a with ⟨a,da⟩
    try dsimp only
    have hv : C → wordMatches a (xs i.val).1 := fun h => (ha.2 h).1
    have hd : C → wordMatches da (xs i.val).2 := fun h => (ha.2 h).2
    apply WP.spec_bind (sqrt_matches hv)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i q
    have hq := hr q rfl
    clear hr
    try dsimp only
    have hqv := fun h : C => (hq h).2
    apply WP.spec_bind (div_matches hh hqv)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i g
    have hg := hr g rfl
    clear hr
    try dsimp only
    have hgv := fun h : C => (hg h).2
    apply WP.spec_bind (mul_matches hgv hd)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i dq
    have hdq := hr dq rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (mul_matches hgv hdq)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i u
    have hu := hr u rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (div_matches hu hqv)
    intro rr hr
    cases rr
    · exact (WP.spec_ok _).mpr (by intro v hv; contradiction)
    rename_i v
    have hv' := hr v rfl
    clear hr
    try dsimp only
    apply WP.spec_bind (neg_matches (fun h => (hv' h).2))
    intro dg hdg
    unfold rounded_ssa.unary
    apply (WP.spec_ok _).mpr
    intro z hz; cases hz
    refine ⟨?_,?_⟩
    · simp [indices,ha.1]
    · intro ht
      have hn := (hg ht).1
      have hg' : wordMatches g (1 / (2*Real.sqrt (xs i.val).1)) := by
        convert hgv ht using 1 <;> field_simp [hn]
      have hdq' : wordMatches dq ((xs i.val).2 / (2*Real.sqrt (xs i.val).1)) := by
        convert hdq ht using 1 <;> field_simp [hn]
      have hdg' : wordMatches dg (-(xs i.val).2 / (4*(Real.sqrt (xs i.val).1)^3)) := by
        convert hdg ht using 1 <;> field_simp [hn] <;> ring
      exact ⟨(hq ht).1,⟨hqv ht,hdq'⟩,rfl,hg',hdg'⟩

end AxiomADResearch.NativeRoundedLocal
