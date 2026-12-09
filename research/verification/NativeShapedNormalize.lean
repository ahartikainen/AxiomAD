import NativeScalarSweepDomain

/-! Independent shaped arithmetic semantics, including strict scalar vs
vector(1) distinction. Literal groups are fixed inputs to the scalarization;
no floating-point folding or native arena decisions enter the specification. -/
namespace AxiomADResearch.NativeShapedNormalize
open NativeScalarGraphCompiler NativeScalarGraphSymbolic NativeScalarGraphReal NativeScalarDAG NativeTraceBudget

inductive Shape where
  | scalar
  | vector (width : Nat)
  deriving DecidableEq, Repr

def Shape.width : Shape → Nat
  | .scalar => 1
  | .vector w => w

def Shape.valid : Shape → Bool
  | .scalar => true
  | .vector w => 0 < w

structure Group (T : Type) where
  shape : Shape
  lanes : List T

def Group.map (f : A → B) (g : Group A) : Group B := ⟨g.shape,g.lanes.map f⟩
def Group.valid (g : Group T) : Bool := g.shape.valid && decide (g.lanes.length = g.shape.width)

structure Algebra (T : Type) where
  zero : T
  apply : Fin 9 → T → T → T → T

structure Hom (a : Algebra A) (b : Algebra B) (f : A → B) : Prop where
  zero : f a.zero = b.zero
  apply : ∀ op x y z, f (a.apply op x y z) = b.apply op (f x) (f y) (f z)

inductive Binary where | add | sub | mul deriving DecidableEq, Repr

def Binary.tag : Binary → Fin 9
  | .add => 3
  | .sub => 4
  | .mul => 5

inductive Special where | neg | square | reciprocal | divide | sqrt | fma deriving DecidableEq, Repr

def Special.tag : Special → Fin 9
  | .neg => 0
  | .square => 1
  | .reciprocal => 2
  | .divide => 6
  | .sqrt => 7
  | .fma => 8

inductive Op where
  | literal (index : Nat)
  | binary (op : Binary) (a b : Nat)
  | scale (a b : Nat)
  | sum (a : Nat)
  | special (op : Special) (a : Nat)
  deriving Repr

def scalar (x : T) : Group T := ⟨.scalar,[x]⟩

def binary (alg : Algebra T) (op : Binary) (a b : Group T) : Option (Group T) :=
  if a.valid && b.valid && decide (a.shape = b.shape) then
    some ⟨a.shape,List.zipWith (fun x y => alg.apply op.tag x y alg.zero) a.lanes b.lanes⟩
  else none

def scale (alg : Algebra T) (a b : Group T) : Option (Group T) :=
  match a.shape,a.lanes with
  | .scalar,[x] => if b.valid then some ⟨b.shape,b.lanes.map (fun y => alg.apply 5 x y alg.zero)⟩ else none
  | _,_ => none

def sum (alg : Algebra T) (a : Group T) : Option (Group T) :=
  if a.valid then some (scalar (a.lanes.foldl (fun x y => alg.apply 3 x y alg.zero) alg.zero)) else none

def Special.shape : Special → Shape
  | .divide => .vector 2
  | .fma => .vector 3
  | _ => .scalar

def special (alg : Algebra T) (op : Special) (a : Group T) : Option (Group T) :=
  if a.shape = op.shape then
    match op,a.lanes with
    | .divide,[x,y] => some (scalar (alg.apply op.tag x y alg.zero))
    | .fma,[x,y,z] => some (scalar (alg.apply op.tag x y z))
    | .neg,[x] | .square,[x] | .reciprocal,[x] | .sqrt,[x] =>
      some (scalar (alg.apply op.tag x alg.zero alg.zero))
    | _,_ => none
  else none

def step (alg : Algebra T) (literals regs : List (Group T)) (op : Op) : Option (Group T) :=
  match op with
  | .literal i => do
    let a ← literals[i]?
    if a.valid then some a else none
  | .binary op a b => do binary alg op (← regs[a]?) (← regs[b]?)
  | .scale a b => do scale alg (← regs[a]?) (← regs[b]?)
  | .sum a => do sum alg (← regs[a]?)
  | .special op a => do special alg op (← regs[a]?)

def run (alg : Algebra T) (literals : List (Group T)) (ops : List Op) (regs : List (Group T)) : Option (List (Group T)) :=
  match ops with
  | [] => some regs
  | op::rest => do
    let a ← step alg literals regs op
    run alg literals rest (regs++[a])

def output (alg : Algebra T) (literals : List (Group T)) (ops : List Op) (regs : List (Group T)) (index : Nat) : Option T := do
  let rs ← run alg literals ops regs
  let r ← rs[index]?
  match r.shape,r.lanes with
  | .scalar,[v] => some v
  | _,_ => none

@[simp] theorem map_shape (f : A → B) (a : Group A) : (a.map f).shape = a.shape := rfl
@[simp] theorem map_valid (f : A → B) (a : Group A) : (a.map f).valid = a.valid := by simp [Group.map,Group.valid]
@[simp] theorem map_scalar (f : A → B) (x : A) : (scalar x).map f = scalar (f x) := rfl

theorem fold_hom (a : Algebra A) (b : Algebra B) (f : A → B) (h : Hom a b f) (xs : List A) (init : A) :
    f (xs.foldl (fun x y => a.apply 3 x y a.zero) init) =
      (xs.map f).foldl (fun x y => b.apply 3 x y b.zero) (f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => simp [ih,h.apply,h.zero]

theorem binary_hom (a : Algebra A) (b : Algebra B) (f : A → B) (h : Hom a b f) (op : Binary) (x y : Group A) :
    Option.map (Group.map f) (binary a op x y) = binary b op (x.map f) (y.map f) := by
  rcases x with ⟨sx,xs⟩
  rcases y with ⟨sy,ys⟩
  simp only [binary,map_valid]
  change Option.map (Group.map f) (if _ then some _ else none) =
    (if ({shape:=sx,lanes:=xs} : Group A).valid && ({shape:=sy,lanes:=ys} : Group A).valid && decide (sx=sy) then some _ else none)
  by_cases hg : (({shape:=sx,lanes:=xs} : Group A).valid && ({shape:=sy,lanes:=ys} : Group A).valid && decide (sx=sy)) = true
  · simp only [ite_eq_left hg,Option.map_some,Group.map,List.map_zipWith,List.zipWith_map,h.apply,h.zero]
  · simp only [ite_eq_right hg,Option.map_none]

theorem scale_hom (a : Algebra A) (b : Algebra B) (f : A → B) (h : Hom a b f) (x y : Group A) :
    Option.map (Group.map f) (scale a x y) = scale b (x.map f) (y.map f) := by
  rcases x with ⟨s,xs⟩
  cases s <;> cases xs with
  | nil => rfl
  | cons v rest =>
    cases rest <;> simp [scale,Group.map,Group.valid,List.map_map,Function.comp_def,h.apply,h.zero]

theorem sum_hom (a : Algebra A) (b : Algebra B) (f : A → B) (h : Hom a b f) (x : Group A) :
    Option.map (Group.map f) (sum a x) = sum b (x.map f) := by
  unfold sum
  simp only [map_valid]
  split
  · simp [Group.map,scalar,fold_hom a b f h,h.zero]
  · rfl

set_option linter.unusedSimpArgs false in
theorem special_hom (a : Algebra A) (b : Algebra B) (f : A → B) (h : Hom a b f) (op : Special) (x : Group A) :
    Option.map (Group.map f) (special a op x) = special b op (x.map f) := by
  rcases x with ⟨s,xs⟩
  unfold special
  change Option.map (Group.map f) (if s = op.shape then _ else none) = (if s = op.shape then _ else none)
  by_cases hg : s = op.shape
  · simp only [ite_eq_left hg]
    cases op <;> cases xs with
    | nil => rfl
    | cons v rest =>
      cases rest with
      | nil => simp [Group.map,scalar,h.apply,h.zero]
      | cons w rest =>
        cases rest with
        | nil => simp [Group.map,scalar,h.apply,h.zero]
        | cons z rest => cases rest <;> simp [Group.map,scalar,h.apply,h.zero]
  · simp only [ite_eq_right hg,Option.map_none]

theorem step_hom (a : Algebra A) (b : Algebra B) (f : A → B) (h : Hom a b f)
    (literals regs : List (Group A)) (op : Op) :
    Option.map (Group.map f) (step a literals regs op) = step b (literals.map (Group.map f)) (regs.map (Group.map f)) op := by
  cases op with
  | literal i =>
    simp only [step,List.getElem?_map]
    cases literals[i]? with
    | none => rfl
    | some x => simp [map_valid]
  | binary op i j =>
    simp only [step,List.getElem?_map]
    cases regs[i]? <;> cases regs[j]? <;> simp [binary_hom a b f h]
  | scale i j =>
    simp only [step,List.getElem?_map]
    cases regs[i]? <;> cases regs[j]? <;> simp [scale_hom a b f h]
  | sum i =>
    simp only [step,List.getElem?_map]
    cases regs[i]? <;> simp [sum_hom a b f h]
  | special op i =>
    simp only [step,List.getElem?_map]
    cases regs[i]? <;> simp [special_hom a b f h]

theorem run_hom (a : Algebra A) (b : Algebra B) (f : A → B) (h : Hom a b f)
    (literals regs : List (Group A)) (ops : List Op) :
    Option.map (List.map (Group.map f)) (run a literals ops regs) =
      run b (literals.map (Group.map f)) ops (regs.map (Group.map f)) := by
  induction ops generalizing regs with
  | nil => rfl
  | cons op ops ih =>
    simp only [run,← step_hom a b f h]
    cases step a literals regs op with
    | none => rfl
    | some v => simpa using ih (regs++[v])

theorem output_hom (a : Algebra A) (b : Algebra B) (f : A → B) (h : Hom a b f)
    (literals regs : List (Group A)) (ops : List Op) (index : Nat) :
    Option.map f (output a literals ops regs index) =
      output b (literals.map (Group.map f)) ops (regs.map (Group.map f)) index := by
  simp only [output,← run_hom a b f h]
  cases run a literals ops regs with
  | none => rfl
  | some rs =>
    change Option.map f (do let r ← rs[index]?; match r.shape,r.lanes with | .scalar,[v] => some v | _,_ => none) = (do let r ← (rs.map (Group.map f))[index]?; match r.shape,r.lanes with | .scalar,[v] => some v | _,_ => none)
    rw [List.getElem?_map]
    cases rs[index]? with
    | none => rfl
    | some r =>
      rcases r with ⟨s,vs⟩
      cases s <;> cases vs with
      | nil => rfl
      | cons v vs => cases vs <;> rfl

def symbolicAlgebra (n : Nat) : Algebra (Expr n) := ⟨zero,Expr.apply⟩
noncomputable def realAlgebra : Algebra ℝ := ⟨0,fun op => realOp op.val⟩

theorem denote_hom (x : Env n) : Hom (symbolicAlgebra n) realAlgebra (denote x) :=
  ⟨denote_zero x,fun _ _ _ _ => rfl⟩

/-- The public shaped expression may share operands and includes literals and
ordered sum reductions. All shapes and index lookups are checked, with no
implicit scalar/vector broadcasting except explicit Scale. -/
theorem shaped_symbolic_sound (x : Env n) (literals regs : List (Group (Expr n))) (ops : List Op) (index : Nat) :
    Option.map (denote x) (output (symbolicAlgebra n) literals ops regs index) =
      output realAlgebra (literals.map (Group.map (denote x))) ops (regs.map (Group.map (denote x))) index :=
  output_hom _ _ _ (denote_hom x) _ _ _ _

end AxiomADResearch.NativeShapedNormalize
