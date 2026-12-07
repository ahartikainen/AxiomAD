import FixedOperatorCompiler

namespace AxiomADResearch.StructuredWire

open scoped BigOperators
open AxiomADResearch
variable {K : Type} [Field K] [DecidableEq K]

private theorem get_ofFn' {α : Type} {k : Nat} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

/-- Canonical structured storage, after wire validation. Sparse rows may
contain repeated columns in the mathematical model (they sum); V3's text
loader additionally requires strictly ordered, unique coordinates. -/
inductive Store (K : Type) : Nat → Nat → Type where
  | dense {m n} (a : Vector (Vector K n) m) : Store K m n
  | diag {n} (d : Vector K n) : Store K n n
  | csr {m n} (r : Vector (List (Fin n × K)) m) : Store K m n

def rowCoeff {n : Nat} (r : List (Fin n × K)) (j : Fin n) : K :=
  (r.map fun p => if p.1 = j then p.2 else 0).sum

def rowApply {n : Nat} (r : List (Fin n × K)) (x : Fin n → K) : K :=
  (r.map fun p => p.2 * x p.1).sum

def rowScatter {n : Nat} (r : List (Fin n × K)) (w : K) (j : Fin n) : K :=
  (r.map fun p => if p.1 = j then w * p.2 else 0).sum

omit [DecidableEq K] in
theorem row_apply_sound {n : Nat} (r : List (Fin n × K)) (x : Fin n → K) :
    rowApply r x = ∑ j, rowCoeff r j * x j := by
  induction r with
  | nil => simp [rowApply,rowCoeff]
  | cons p r ih =>
    simp only [rowApply,List.map_cons,List.sum_cons,rowCoeff] at ih ⊢
    rw [ih]
    simp only [add_mul,Finset.sum_add_distrib]
    congr 1
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

omit [DecidableEq K] in
theorem row_scatter_sound {n : Nat} (r : List (Fin n × K)) (w : K) (j : Fin n) :
    rowScatter r w j = rowCoeff r j * w := by
  induction r with
  | nil => simp [rowScatter,rowCoeff]
  | cons p r ih =>
    simp only [rowScatter,rowCoeff,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,add_mul]
    by_cases h : p.1 = j <;> simp [h,mul_comm]

variable {m n : Nat}

def denoteStore : {m n : Nat} → Store K m n → Matrix (Fin m) (Fin n) K
  | _,_,.dense a => fun i j => (a.get i).get j
  | _,_,.diag d => Matrix.diagonal d.get
  | _,_,.csr rows => fun i j => rowCoeff (rows.get i) j

def applyStore : {m n : Nat} → Store K m n → (Fin n → K) → Fin m → K
  | _,_,.dense a,x => fun i => ∑ j, (a.get i).get j * x j
  | _,_,.diag d,x => fun i => d.get i * x i
  | _,_,.csr rows,x => fun i => rowApply (rows.get i) x

/-- Same exact sums as the native row-wise scatter in reverse, without
storing the dense transpose. The summation order is not a float contract. -/
def reverseStore : {m n : Nat} → Store K m n → (Fin m → K) → Fin n → K
  | _,_,.dense a,w => fun j => ∑ i, (a.get i).get j * w i
  | _,_,.diag d,w => fun j => d.get j * w j
  | _,_,.csr rows,w => fun j => ∑ i, rowScatter (rows.get i) (w i) j

omit [DecidableEq K] in
theorem store_action (s : Store K m n) (x : Fin n → K) :
    applyStore s x = (denoteStore s).mulVec x := by
  cases s with
  | dense a => rfl
  | diag d => funext i; exact (Matrix.mulVec_diagonal d.get x i).symm
  | csr r => funext i; exact row_apply_sound (r.get i) x

omit [DecidableEq K] in
theorem store_reverse (s : Store K m n) (w : Fin m → K) :
    reverseStore s w = (denoteStore s).transpose.mulVec w := by
  cases s with
  | dense a => rfl
  | diag d =>
    have h : (Matrix.diagonal d.get).transpose = Matrix.diagonal d.get := by
      ext i j
      by_cases he : i = j
      · subst j; rfl
      · simp [Matrix.transpose_apply,Matrix.diagonal,he,Ne.symm he]
    funext j
    change d.get j * w j = (Matrix.diagonal d.get).transpose.mulVec w j
    rw [h,Matrix.mulVec_diagonal]
  | csr r =>
    funext j
    simp only [reverseStore,denoteStore,Matrix.mulVec,Matrix.transpose,dotProduct,row_scatter_sound]
    rfl

/-- A rank-k wire matrix stores U and V in row-major order. Lowering
applies V then U, and reverse applies their transposes in reverse order. -/
def rankAction {k : Nat} (u : Store K m k) (v : Store K k n) (x : Fin n → K) : Fin m → K :=
  let t := Vector.ofFn (applyStore v x)
  applyStore u t.get

def rankReverse {k : Nat} (u : Store K m k) (v : Store K k n) (w : Fin m → K) : Fin n → K :=
  let t := Vector.ofFn (reverseStore u w)
  reverseStore v t.get

omit [DecidableEq K] in
theorem rank_action {k : Nat} (u : Store K m k) (v : Store K k n) (x : Fin n → K) :
    rankAction u v x = (denoteStore u * denoteStore v).mulVec x := by
  dsimp only [rankAction]
  rw [show (Vector.ofFn (applyStore v x)).get = applyStore v x from funext (get_ofFn' _),store_action,store_action,Matrix.mulVec_mulVec]

omit [DecidableEq K] in
theorem rank_reverse {k : Nat} (u : Store K m k) (v : Store K k n) (w : Fin m → K) :
    rankReverse u v w = (denoteStore u * denoteStore v).transpose.mulVec w := by
  dsimp only [rankReverse]
  rw [show (Vector.ofFn (reverseStore u w)).get = reverseStore u w from funext (get_ofFn' _),store_reverse,store_reverse,Matrix.mulVec_mulVec,Matrix.transpose_mul]

/-- One general axis action of I_outer ⊗ A ⊗ I_inner, the native primitive.
The tuple coordinates correspond to the flat row-major buffer. -/
def axis {o l : Nat} (s : Store K m n) (x : Fin o → Fin n → Fin l → K) : Fin o → Fin m → Fin l → K :=
  fun b i k => applyStore s (fun j => x b j k) i

def axisReverse {o l : Nat} (s : Store K m n) (w : Fin o → Fin m → Fin l → K) : Fin o → Fin n → Fin l → K :=
  fun b j k => reverseStore s (fun i => w b i k) j

omit [DecidableEq K] in
theorem axis_action {o l : Nat} (s : Store K m n) (x : Fin o → Fin n → Fin l → K) (b : Fin o) (i : Fin m) (k : Fin l) :
    axis s x b i k = ∑ j, denoteStore s i j * x b j k := by
  simp only [axis,store_action,Matrix.mulVec,dotProduct]

omit [DecidableEq K] in
theorem axis_reverse {o l : Nat} (s : Store K m n) (w : Fin o → Fin m → Fin l → K) (b : Fin o) (j : Fin n) (k : Fin l) :
    axisReverse s w b j k = ∑ i, denoteStore s i j * w b i k := by
  simp only [axisReverse,store_reverse,Matrix.mulVec,Matrix.transpose_apply,dotProduct]

/-- Flat index calculation used by the native axis kernels. -/
def flatten {o n l : Nat} (b : Fin o) (j : Fin n) (k : Fin l) : Fin (o*n*l) :=
  ⟨(b.val*n+j.val)*l+k.val, by
    have h : b.val*n+j.val < o*n := by
      calc
        b.val*n+j.val < b.val*n+n := Nat.add_lt_add_left j.isLt _
        _ = (b.val+1)*n := by ring
        _ ≤ o*n := Nat.mul_le_mul_right n b.isLt
    calc
      (b.val*n+j.val)*l+k.val < (b.val*n+j.val)*l+l := Nat.add_lt_add_left k.isLt _
      _ = (b.val*n+j.val+1)*l := by ring
      _ ≤ o*n*l := Nat.mul_le_mul_right l h⟩

theorem flatten_val {o n l : Nat} (b : Fin o) (j : Fin n) (k : Fin l) :
    (flatten b j k).val = (b.val*n+j.val)*l+k.val := rfl

theorem flatten_equiv {o n l : Nat} (b : Fin o) (j : Fin n) (k : Fin l) :
    flatten b j k = finProdFinEquiv (finProdFinEquiv (b,j),k) := by
  apply Fin.ext
  simp [flatten,finProdFinEquiv]
  ring

/-- Two axis contractions in the native execution order: B acts on each
input batch, then A acts along the strided axis. -/
def kronAxes {ma na mb nb : Nat} (a : Store K ma na) (b : Store K mb nb)
    (x : Fin na × Fin nb → K) : Fin ma × Fin mb → K :=
  let mid := Vector.ofFn (fun j : Fin na => Vector.ofFn (applyStore b (fun l => x (j,l))))
  fun r => applyStore a (fun j => (mid.get j).get r.2) r.1

def kronAxesReverse {ma na mb nb : Nat} (a : Store K ma na) (b : Store K mb nb)
    (w : Fin ma × Fin mb → K) : Fin na × Fin nb → K :=
  let mid := Vector.ofFn (fun j : Fin na => Vector.ofFn (fun k : Fin mb => reverseStore a (fun i => w (i,k)) j))
  fun c => reverseStore b (mid.get c.1).get c.2

omit [DecidableEq K] in
theorem kron_action {ma na mb nb : Nat} (a : Store K ma na) (b : Store K mb nb)
    (x : Fin na × Fin nb → K) :
    kronAxes a b x = Matrix.mulVec (fun r c => denoteStore a r.1 c.1 * denoteStore b r.2 c.2) x := by
  funext r
  simp only [kronAxes,get_ofFn',store_action,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

omit [DecidableEq K] in
theorem kron_reverse {ma na mb nb : Nat} (a : Store K ma na) (b : Store K mb nb)
    (w : Fin ma × Fin mb → K) :
    kronAxesReverse a b w = Matrix.mulVec (fun c r => denoteStore a r.1 c.1 * denoteStore b r.2 c.2) w := by
  funext c
  simp only [kronAxesReverse,get_ofFn',store_reverse,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Fixed linear part of the structured wire IR. Composition and addition
lower to shared vector-register instructions. No approximate factorization. -/
inductive Plan (K : Type) : Nat → Nat → Type where
  | linear {m n : Nat} (s : Store K m n) : Plan K m n
  | lowrank {m n k : Nat} (u : Vector (Vector K k) m) (v : Vector (Vector K n) k) : Plan K m n
  | kron {m n : Nat} (p : KroneckerShapes.Candidate K m n) : Plan K m n
  | add {m n : Nat} (a b : Plan K m n) : Plan K m n
  | chain {m k n : Nat} (a : Plan K m k) (b : Plan K k n) : Plan K m n

def denote : {m n : Nat} → Plan K m n → Matrix (Fin m) (Fin n) K
  | _,_,.linear s => denoteStore s
  | _,_,.lowrank u v => denoteStore (.dense u) * denoteStore (.dense v)
  | _,_,.kron p => KroneckerShapes.denote p
  | _,_,.add a b => denote a + denote b
  | _,_,.chain a b => denote a * denote b

def run : {m n : Nat} → Plan K m n → (Fin n → K) → Fin m → K
  | _,_,.linear s,x => applyStore s x
  | _,_,.lowrank u v,x => rankAction (.dense u) (.dense v) x
  | _,_,.kron p,x =>
    let y := kronAxes (.dense p.factors.left) (.dense p.factors.right) (fun j => x (KroneckerShapes.flat p.cols j))
    fun i => y ((KroneckerShapes.flat p.rows).symm i)
  | _,_,.add a b,x =>
    let y := Vector.ofFn (run a x)
    let z := Vector.ofFn (run b x)
    fun i => y.get i+z.get i
  | _,_,.chain a b,x => run a (Vector.ofFn (run b x)).get

def reverse : {m n : Nat} → Plan K m n → (Fin m → K) → Fin n → K
  | _,_,.linear s,w => reverseStore s w
  | _,_,.lowrank u v,w => rankReverse (.dense u) (.dense v) w
  | _,_,.kron p,w =>
    let x := kronAxesReverse (.dense p.factors.left) (.dense p.factors.right) (fun i => w (KroneckerShapes.flat p.rows i))
    fun j => x ((KroneckerShapes.flat p.cols).symm j)
  | _,_,.add a b,w =>
    let x := Vector.ofFn (reverse a w)
    let y := Vector.ofFn (reverse b w)
    fun j => x.get j+y.get j
  | _,_,.chain a b,w => reverse b (Vector.ofFn (reverse a w)).get

omit [DecidableEq K] in
theorem run_sound (p : Plan K m n) (x : Fin n → K) : run p x = (denote p).mulVec x := by
  induction p with
  | linear s => exact store_action s x
  | lowrank u v => exact rank_action (.dense u) (.dense v) x
  | kron p =>
    funext i
    simp only [run,kron_action,denoteStore,Matrix.mulVec,dotProduct,denote,KroneckerShapes.denote,Kronecker.entry]
    exact Fintype.sum_equiv (KroneckerShapes.flat p.cols) _ _ (fun j => by simp)
  | add a b ha hb =>
    funext i
    simp only [run,get_ofFn',ha,hb,denote,Matrix.add_mulVec,Pi.add_apply]
  | chain a b ha hb =>
    simp only [run,denote]
    rw [show (Vector.ofFn (run b x)).get = run b x from funext (get_ofFn' _),ha,hb,Matrix.mulVec_mulVec]

omit [DecidableEq K] in
theorem reverse_sound (p : Plan K m n) (w : Fin m → K) : reverse p w = (denote p).transpose.mulVec w := by
  induction p with
  | linear s => exact store_reverse s w
  | lowrank u v => exact rank_reverse (.dense u) (.dense v) w
  | kron p =>
    funext j
    simp only [reverse,kron_reverse,denoteStore,Matrix.mulVec,dotProduct,denote,Matrix.transpose_apply,KroneckerShapes.denote,Kronecker.entry]
    exact Fintype.sum_equiv (KroneckerShapes.flat p.rows) _ _ (fun i => by simp)
  | add a b ha hb =>
    funext j
    simp only [reverse,get_ofFn',ha,hb,denote,Matrix.transpose_add,Matrix.add_mulVec,Pi.add_apply]
  | chain a b ha hb =>
    simp only [reverse,denote,Matrix.transpose_mul]
    rw [show (Vector.ofFn (reverse a w)).get = reverse a w from funext (get_ofFn' _),hb,ha,Matrix.mulVec_mulVec]

/-- Lower the previous fixed typed plan; zero becomes empty CSR, outer
products become rank-one factors, and scales become diagonal stages. -/
def lowerTyped : {m n : Nat} → TypedOperator.Plan K m n → Plan K m n
  | _,_,.zero m n => .linear (.csr (Vector.ofFn (fun _ : Fin m => ([] : List (Fin n × K)))))
  | _,_,.identity n => .linear (.diag (Vector.ofFn (fun _ : Fin n => 1)))
  | _,_,.dense a => .linear (.dense a)
  | _,_,.diagonal d => .linear (.diag d)
  | _,_,.outer u v => .lowrank (k := 1) (Vector.ofFn (fun i => Vector.ofFn (fun _ => u.get i)))
      (Vector.ofFn (fun _ => v))
  | m,_,.scale a p => .chain (.linear (.diag (Vector.ofFn (fun _ : Fin m => a)))) (lowerTyped p)
  | _,_,.add a b => .add (lowerTyped a) (lowerTyped b)
  | _,_,.chain a b => .chain (lowerTyped a) (lowerTyped b)

omit [DecidableEq K] in
theorem lower_typed_sound (p : TypedOperator.Plan K m n) : denote (lowerTyped p) = TypedOperator.denote p := by
  induction p with
  | zero m n => ext i j; simp [lowerTyped,denote,denoteStore,get_ofFn',rowCoeff,TypedOperator.denote]
  | identity n =>
    ext i j
    simp only [lowerTyped,denote,denoteStore,TypedOperator.denote,Matrix.diagonal,Matrix.one_apply,get_ofFn']
    rfl
  | dense a => rfl
  | diagonal d => rfl
  | outer u v =>
    ext i j
    simp only [lowerTyped,denote]
    rw [Matrix.mul_apply]
    simp [denoteStore,get_ofFn',TypedOperator.denote]
  | scale a p ih =>
    ext i j
    simp only [lowerTyped,denote,denoteStore,ih,TypedOperator.denote]
    rw [Matrix.diagonal_mul]
    simp [get_ofFn',Matrix.smul_apply]
  | add a b ha hb => simp only [lowerTyped,denote,TypedOperator.denote,ha,hb]
  | chain a b ha hb => simp only [lowerTyped,denote,TypedOperator.denote,ha,hb]

def lower (p : FixedCompiler.Kernel K m n) : Plan K m n :=
  match p with
  | .typed q => lowerTyped q
  | .sparse r _ => .linear (.csr r)
  | .kron q => .kron q

omit [DecidableEq K] in
theorem lower_primal (p : FixedCompiler.Kernel K m n) (x : Vector K n) :
    run (lower p) x.get = (FixedCompiler.run p x).get := by
  cases p with
  | typed q => rw [run_sound,lower,lower_typed_sound,FixedCompiler.run,TypedOperator.run_sound]
  | sparse r c => funext i; simp only [lower,run,applyStore,FixedCompiler.run,get_ofFn']; rfl
  | kron q => rw [run_sound,lower,denote]; funext i; simp only [FixedCompiler.run,get_ofFn',KroneckerShapes.run_sound]

omit [DecidableEq K] in
/-- Every recognized certified fixed operator can be lowered without changing
its exact matrix. The reverse theorem follows from this, even though V3
stores CSR only once instead of a separate transpose. -/
theorem lower_certified (a : Matrix (Fin m) (Fin n) K) (p : FixedCompiler.Certified a) :
    denote (lower p.kernel) = a := by
  apply Matrix.mulVec_injective
  funext x
  rw [← run_sound]
  have h := lower_primal p.kernel (Vector.ofFn x)
  rw [p.primal] at h
  have he : (Vector.ofFn x).get = x := funext (get_ofFn' _)
  rwa [he] at h

omit [DecidableEq K] in
theorem lower_certified_reverse (a : Matrix (Fin m) (Fin n) K) (p : FixedCompiler.Certified a) (w : Fin m → K) :
    reverse (lower p.kernel) w = a.transpose.mulVec w := by
  rw [reverse_sound,lower_certified]

/-- Experimental text adapter for the exact typed plan. The native loader
checks limits, shapes, and CSR canonical ordering. A complete text roundtrip
and Rust refinement theorem are separate obligations. -/
def token (x : ℚ) : String := s!"l:{x.num}:{x.den}"
def denseTokens {m n : Nat} (a : Vector (Vector ℚ n) m) : List String :=
  a.toList.flatMap fun r => r.toList.map token

def encodeStore (r : Nat) : {m n : Nat} → Store ℚ m n → String
  | m,n,.dense a => String.intercalate " " (["mat",toString r,toString m,toString n] ++ denseTokens a)
  | n,_,.diag d => String.intercalate " " (["diag",toString r,toString n] ++ d.toList.map token)
  | m,n,.csr rs =>
    let es := (List.finRange m).flatMap fun i => (rs.get i).map fun p => [toString i.val,toString p.1.val,token p.2]
    String.intercalate " " (["csr",toString r,toString m,toString n,toString es.length] ++ es.flatten)

/-- `src` is an absolute register number; `next` is the next unused number.
Every emitted fragment returns its result in the most recent register. -/
def emit : {m n : Nat} → Plan ℚ m n → Nat → Nat → List String × Nat
  | _,_,.linear s,src,next => ([encodeStore (next-1-src) s],next+1)
  | m,n,.lowrank (k := k) u v,src,next =>
    ([String.intercalate " " (["lowrank",toString (next-1-src),toString m,toString n,toString k] ++
      denseTokens u ++ denseTokens v)],next+1)
  | _,_,.kron p,src,next =>
    ([String.intercalate " " (["kron",toString (next-1-src),toString p.rows.a,toString p.cols.a,
      toString p.rows.b,toString p.cols.b] ++ denseTokens p.factors.left ++ denseTokens p.factors.right)],next+1)
  | _,_,.add a b,src,next =>
    let (as_,j) := emit a src next
    let (bs,k) := emit b src j
    (as_ ++ bs ++ [s!"add {k-j} 0"],k+1)
  | _,_,.chain a b,src,next =>
    let (bs,j) := emit b src next
    let (as_,k) := emit a (j-1) j
    (bs ++ as_,k)

def exportWire (p : Plan ℚ m n) : String :=
  String.intercalate "\n" (["AXIOMAD 3",s!"inputs 0 0 {n}"] ++ (emit p 0 1).1 ++ ["output 0"])

theorem emit_nonempty (p : Plan ℚ m n) (src next : Nat) : next < (emit p src next).2 := by
  induction p generalizing src next with
  | linear s => simp [emit]
  | lowrank u v => simp [emit]
  | kron p => simp [emit]
  | add a b ha hb =>
    simp only [emit]
    have h1 := ha src next
    have h2 := hb src (emit a src next).2
    omega
  | chain a b ha hb =>
    simp only [emit]
    exact (hb src next).trans (ha ((emit b src next).2-1) (emit b src next).2)

theorem depth_roundtrip (src next : Nat) (h : src < next) :
    next-1-src < next ∧ next-1-(next-1-src) = src := by omega

theorem emit_length (p : Plan ℚ m n) (src next : Nat) :
    (emit p src next).2 = next + (emit p src next).1.length := by
  induction p generalizing src next with
  | linear s => simp [emit]
  | lowrank u v => simp [emit]
  | kron p => simp [emit]
  | add a b ha hb =>
    simp only [emit,List.length_append,List.length_cons,List.length_nil]
    have h1 := ha src next
    have h2 := hb src (emit a src next).2
    omega
  | chain a b ha hb =>
    simp only [emit,List.length_append]
    have h1 := hb src next
    have h2 := ha ((emit b src next).2-1) (emit b src next).2
    omega

/-- Export fixture from the existing typed plan, plus a CSR and a Kronecker
stage. It is also executed by the Rust conformance tests. -/
def fixturePlan : Plan ℚ 4 4 :=
  let t : TypedOperator.Plan ℚ 4 4 := .add (.outer (Vector.ofFn fun i => (i.val : ℚ)+1)
    (Vector.ofFn fun j => (j.val : ℚ)-1)) (.diagonal (Vector.ofFn fun i => (i.val : ℚ)+2))
  let r : KroneckerShapes.Split 4 := ⟨2,2,by decide,by decide,by decide⟩
  let p : KroneckerShapes.Candidate ℚ 4 4 := ⟨r,r,
    ⟨Vector.ofFn fun i => Vector.ofFn fun j => (i.val : ℚ)+2*(j.val : ℚ)+1,
     Vector.ofFn fun i => Vector.ofFn fun j => if i=j then 2 else 1⟩⟩
  let s : Store ℚ 4 4 := .csr (Vector.ofFn fun i => [(i,1),(⟨(i.val+1)%4,by omega⟩,2)].mergeSort (fun a b => a.1.val ≤ b.1.val))
  .chain (.kron p) (.chain (.linear s) (lowerTyped t))

#eval do
  let x : Fin 4 → ℚ := fun i => (![1,2,-1,3] : Fin 4 → ℚ) i
  let w : Fin 4 → ℚ := fun i => (![2,-1,0,1] : Fin 4 → ℚ) i
  let dx : Fin 4 → ℚ := fun i => (![0,1,-1,2] : Fin 4 → ℚ) i
  let dw : Fin 4 → ℚ := fun i => (![1,0,1,-1] : Fin 4 → ℚ) i
  unless (List.finRange 4).all (fun i => run fixturePlan x i == (denote fixturePlan).mulVec x i &&
      reverse fixturePlan w i == (denote fixturePlan).transpose.mulVec w i) do
    throw (IO.userError "structured lowering conformance")
  IO.println "BEGIN_STRUCTURED_FIXTURE"
  IO.println (exportWire fixturePlan)
  IO.println "END_STRUCTURED_FIXTURE"
  IO.println s!"STRUCTURED_VALUES {(List.finRange 4).map (run fixturePlan x)}"
  IO.println s!"STRUCTURED_JVP {(List.finRange 4).map (run fixturePlan dx)}"
  IO.println s!"STRUCTURED_VJP {(List.finRange 4).map (reverse fixturePlan w)}"
  IO.println s!"STRUCTURED_DVJP {(List.finRange 4).map (reverse fixturePlan dw)}"

end AxiomADResearch.StructuredWire
