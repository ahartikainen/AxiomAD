import NativeScalarGraphReal

/-! Independent symbolic lowering of a normalized scalar AD tape. The local
formulas are the same generic formula specification used in the extracted
Rust proof; expression evaluation is proved to commute with every sweep.
This is a reference compiler, not yet the native shaped V4 planner. -/
namespace AxiomADResearch.NativeScalarGraphSymbolic
open NativeScalarGraphReal NativeLocalReal NativeTraceBudget NativeScalarLocal
  NativeV4ScalarFormula native_guards

inductive Expr (n : Nat) where
  | input : Fin n → Expr n
  | constant : Fin 3 → Expr n
  | apply : Fin 9 → Expr n → Expr n → Expr n → Expr n
  deriving Inhabited

noncomputable def denote (x : Env n) : Expr n → ℝ
  | .input i => x i
  | .constant c => (c.val : ℝ)
  | .apply op a b c => realOp op.val (denote x a) (denote x b) (denote x c)

def zero : Expr n := .constant 0
def one : Expr n := .constant 1
def two : Expr n := .constant 2
def neg (a : Expr n) : Expr n := .apply 0 a zero zero
def add (a b : Expr n) : Expr n := .apply 3 a b zero
def sub (a b : Expr n) : Expr n := .apply 4 a b zero
def mul (a b : Expr n) : Expr n := .apply 5 a b zero
def divide (a b : Expr n) : Expr n := .apply 6 a b zero
def root (a : Expr n) : Expr n := .apply 7 a zero zero
def fused (a b c : Expr n) : Expr n := .apply 8 a b c

@[simp] theorem denote_zero (x : Env n) : denote x (zero : Expr n) = 0 := by simp [zero,denote]
@[simp] theorem denote_one (x : Env n) : denote x (one : Expr n) = 1 := by simp [one,denote]
@[simp] theorem denote_two (x : Env n) : denote x (two : Expr n) = 2 := by simp [two,denote]
@[simp] theorem denote_neg (x : Env n) (a : Expr n) : denote x (neg a) = -denote x a := by rfl
@[simp] theorem denote_add (x : Env n) (a b : Expr n) : denote x (add a b) = denote x a + denote x b := by rfl
@[simp] theorem denote_sub (x : Env n) (a b : Expr n) : denote x (sub a b) = denote x a - denote x b := by rfl
@[simp] theorem denote_mul (x : Env n) (a b : Expr n) : denote x (mul a b) = denote x a * denote x b := by rfl
@[simp] theorem denote_divide (x : Env n) (a b : Expr n) : denote x (divide a b) = denote x a / denote x b := by rfl
@[simp] theorem denote_root (x : Env n) (a : Expr n) : denote x (root a) = Real.sqrt (denote x a) := by rfl
@[simp] theorem denote_fused (x : Env n) (a b c : Expr n) : denote x (fused a b c) = denote x a * denote x b + denote x c := by rfl

def symbolicOps : Operations (Expr n) := ⟨add,sub,mul,divide,neg⟩

def symbolicLocal (op : Nat) (a b c : Expr n) : ScalarLocal (Expr n) :=
  (localSpec symbolicOps root fused op a b c zero one two).getD
    ⟨zero,(zero,zero,zero),(zero,zero,zero,zero,zero,zero)⟩

def mapLocal (f : A → B) (l : ScalarLocal A) : ScalarLocal B :=
  ⟨f l.value,(f l.gradient.1,f l.gradient.2.1,f l.gradient.2.2),
    (f l.hessian.1,f l.hessian.2.1,f l.hessian.2.2.1,
     f l.hessian.2.2.2.1,f l.hessian.2.2.2.2.1,f l.hessian.2.2.2.2.2)⟩

theorem symbolic_local_sound (x : Env n) (op : Nat) (a b c : Expr n) (ho : op ≤ 8) :
    mapLocal (denote x) (symbolicLocal op a b c) =
      localReal op (denote x a) (denote x b) (denote x c) := by
  interval_cases op <;> simp [mapLocal,symbolicLocal,localSpec,symbolicOps,localReal,realOps]

abbrev SEnv (n k : Nat) := Fin k → Expr n
noncomputable def interpret (x : Env n) (v : SEnv n k) : Env k := fun i => denote x (v i)

theorem interpret_snoc (x : Env n) (v : SEnv n k) (e : Expr n) :
    interpret x (Fin.snoc v e) = Fin.snoc (interpret x v) (denote x e) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [interpret]

def symValue (r : Row k) (v : SEnv n k) : Expr n := .apply r.op (v r.a) (v r.b) (v r.c)

theorem sym_value_sound (x : Env n) (r : Row k) (v : SEnv n k) :
    denote x (symValue r v) = value r (interpret x v) := rfl

def symLocal (r : Row k) (v : SEnv n k) : ScalarLocal (Expr n) :=
  symbolicLocal r.op.val (v r.a) (v r.b) (v r.c)

theorem sym_local_sound (x : Env n) (r : Row k) (v : SEnv n k) :
    mapLocal (denote x) (symLocal r v) = localJet r (interpret x v) :=
  symbolic_local_sound x _ _ _ _ (by omega)

def sum3 (a b c : Expr n) : Expr n := add (add a b) c

def symTangent (r : Row k) (v d : SEnv n k) : Expr n :=
  let g := (symLocal r v).gradient
  sum3 (mul g.1 (d r.a)) (mul g.2.1 (d r.b)) (mul g.2.2 (d r.c))

theorem sym_tangent_sound (x : Env n) (r : Row k) (v d : SEnv n k) :
    denote x (symTangent r v d) = tangent r (interpret x v) (interpret x d) := by
  have h := sym_local_sound x r v
  have hg := congrArg ScalarLocal.gradient h
  simp only [mapLocal] at hg
  simp [symTangent,sum3,tangent,contractGradient,interpret,← hg]

def symEval : Tape k m → SEnv n k → SEnv n m
  | .done, v => v
  | .step r rest, v => symEval rest (Fin.snoc v (symValue r v))

def symForward : Tape k m → SEnv n k → SEnv n k → SEnv n m
  | .done, _, d => d
  | .step r rest, v, d => symForward rest (Fin.snoc v (symValue r v)) (Fin.snoc d (symTangent r v d))

theorem sym_eval_sound (x : Env n) (t : Tape k m) (v : SEnv n k) :
    interpret x (symEval t v) = eval t (interpret x v) := by
  induction t with
  | done => rfl
  | step r rest ih => simp only [symEval,eval,ih,interpret_snoc,sym_value_sound]

theorem sym_forward_sound (x : Env n) (t : Tape k m) (v d : SEnv n k) :
    interpret x (symForward t v d) = forward t (interpret x v) (interpret x d) := by
  induction t with
  | done => rfl
  | step r rest ih => simp only [symForward,forward,ih,interpret_snoc,sym_value_sound,sym_tangent_sound]

def symAddAt (w : SEnv n k) (i : Fin k) (a : Expr n) : SEnv n k :=
  fun j => if j = i then add (w j) a else w j

theorem sym_addAt_sound (x : Env n) (w : SEnv n k) (i : Fin k) (a : Expr n) :
    interpret x (symAddAt w i a) = addAt (interpret x w) i (denote x a) := by
  funext j
  by_cases h : j = i <;> simp [interpret,symAddAt,addAt,h]

def symPull (r : Row k) (v : SEnv n k) (a : Expr n) (w : SEnv n k) : SEnv n k :=
  let g := (symLocal r v).gradient
  symAddAt (symAddAt (symAddAt w r.a (mul a g.1)) r.b (mul a g.2.1)) r.c (mul a g.2.2)

theorem sym_pull_sound (x : Env n) (r : Row k) (v : SEnv n k) (a : Expr n) (w : SEnv n k) :
    interpret x (symPull r v a w) = pull r (interpret x v) (denote x a) (interpret x w) := by
  have hg := congrArg ScalarLocal.gradient (sym_local_sound x r v)
  simp only [mapLocal] at hg
  simp [symPull,pull,sym_addAt_sound,← hg]

def symTail (w : SEnv n (k+1)) : SEnv n k := fun i => w i.castSucc

theorem sym_tail_sound (x : Env n) (w : SEnv n (k+1)) :
    interpret x (symTail w) = tail (interpret x w) := rfl

def symReverse : Tape k m → SEnv n k → SEnv n m → SEnv n k
  | .done, _, w => w
  | .step r rest, v, w =>
    let g := symReverse rest (Fin.snoc v (symValue r v)) w
    symPull r v (g (Fin.last _)) (symTail g)

theorem sym_reverse_sound (x : Env n) (t : Tape k m) (v : SEnv n k) (w : SEnv n m) :
    interpret x (symReverse t v w) = reverse t (interpret x v) (interpret x w) := by
  induction t with
  | done => rfl
  | step r rest ih =>
    simp only [symReverse,reverse,sym_pull_sound,sym_tail_sound]
    have h := ih (Fin.snoc v (symValue r v)) w
    rw [interpret_snoc,sym_value_sound] at h
    rw [← h] ; rfl

def symHvpLocal (r : Row k) (v d : SEnv n k) : Expr n × Expr n × Expr n :=
  let (h00,h01,h02,h11,h12,h22) := (symLocal r v).hessian
  let (a,b,c) := (d r.a,d r.b,d r.c)
  (sum3 (mul h00 a) (mul h01 b) (mul h02 c),
   sum3 (mul h01 a) (mul h11 b) (mul h12 c),
   sum3 (mul h02 a) (mul h12 b) (mul h22 c))

theorem sym_hvp_local_sound (x : Env n) (r : Row k) (v d : SEnv n k) :
    let h := symHvpLocal r v d
    (denote x h.1,denote x h.2.1,denote x h.2.2) = localHvp r (interpret x v) (interpret x d) := by
  have hh := congrArg ScalarLocal.hessian (sym_local_sound x r v)
  simp only [mapLocal] at hh
  simp [symHvpLocal,sum3,localHvp,contractHessian,interpret,← hh]

def symPullTangent (r : Row k) (v d : SEnv n k) (a da : Expr n) (dw : SEnv n k) : SEnv n k :=
  let g := (symLocal r v).gradient
  let h := symHvpLocal r v d
  symAddAt (symAddAt (symAddAt dw r.a (add (mul da g.1) (mul a h.1))) r.b
    (add (mul da g.2.1) (mul a h.2.1))) r.c (add (mul da g.2.2) (mul a h.2.2))

theorem sym_pull_tangent_sound (x : Env n) (r : Row k) (v d : SEnv n k) (a da : Expr n) (dw : SEnv n k) :
    interpret x (symPullTangent r v d a da dw) =
      pullTangent r (interpret x v) (interpret x d) (denote x a) (denote x da) (interpret x dw) := by
  have hg := congrArg ScalarLocal.gradient (sym_local_sound x r v)
  simp only [mapLocal] at hg
  have hh := sym_hvp_local_sound x r v d
  simp [symPullTangent,pullTangent,sym_addAt_sound,← hg,← hh]

def symReverseTangent : Tape k m → SEnv n k → SEnv n k → SEnv n m → SEnv n m → SEnv n k
  | .done, _, _, _, dw => dw
  | .step r rest, v, d, w, dw =>
    let v' := Fin.snoc v (symValue r v)
    let d' := Fin.snoc d (symTangent r v d)
    let g := symReverse rest v' w
    let dg := symReverseTangent rest v' d' w dw
    symPullTangent r v d (g (Fin.last _)) (dg (Fin.last _)) (symTail dg)

theorem sym_reverse_tangent_sound (x : Env n) (t : Tape k m) (v d : SEnv n k) (w dw : SEnv n m) :
    interpret x (symReverseTangent t v d w dw) =
      reverseTangent t (interpret x v) (interpret x d) (interpret x w) (interpret x dw) := by
  induction t with
  | done => rfl
  | step r rest ih =>
    simp only [symReverseTangent,reverseTangent,sym_pull_tangent_sound,sym_tail_sound]
    have hg := sym_reverse_sound x rest (Fin.snoc v (symValue r v)) w
    have hd := ih (Fin.snoc v (symValue r v)) (Fin.snoc d (symTangent r v d)) w dw
    rw [interpret_snoc,sym_value_sound] at hg
    rw [interpret_snoc,sym_value_sound,interpret_snoc,sym_tangent_sound] at hd
    rw [← hg,← hd] ; rfl

def symUnit (i : Fin k) : SEnv n k := fun j => if j = i then one else zero

theorem sym_unit_sound (x : Env n) (i : Fin k) : interpret x (symUnit i) = unit i := by
  funext j
  by_cases h : j = i <;> simp [interpret,symUnit,unit,h]

def symGradient (t : Tape k m) (v : SEnv n k) (output : Fin m) : SEnv n k :=
  symReverse t v (symUnit output)

def symHvp (t : Tape k m) (v d : SEnv n k) (output : Fin m) : SEnv n k :=
  symReverseTangent t v d (symUnit output) (fun _ => zero)

theorem sym_gradient_sound (x : Env n) (t : Tape k m) (v : SEnv n k) (output : Fin m) :
    interpret x (symGradient t v output) = gradient t (interpret x v) output := by
  rw [symGradient,sym_reverse_sound,sym_unit_sound,gradient]

theorem sym_hvp_sound (x : Env n) (t : Tape k m) (v d : SEnv n k) (output : Fin m) :
    interpret x (symHvp t v d output) = hvp t (interpret x v) (interpret x d) output := by
  rw [symHvp,sym_reverse_tangent_sound,sym_unit_sound,hvp]
  congr 1

end AxiomADResearch.NativeScalarGraphSymbolic
