import FinitePlanSearch

namespace AxiomADResearch.OptimalChain
open AxiomADResearch.FiniteSearch

inductive Tree where
  | leaf
  | join (left right : Tree)
  deriving Repr, DecidableEq, BEq

def Tree.leaves : Tree → Nat
  | .leaf => 1
  | .join l r => l.leaves + r.leaves

theorem leaves_pos (t : Tree) : 0 < t.leaves := by
  induction t <;> simp [Tree.leaves]; omega

/-- Dense scalar multiplication count for dimensions d[start..start+leaves]. -/
def cost (d : Nat → Nat) (i : Nat) : Tree → Nat
  | .leaf => 0
  | .join l r => cost d i l + cost d (i+l.leaves) r +
      d i * d (i+l.leaves) * d (i+l.leaves+r.leaves)

abbrev Entry := Candidate Tree
abbrev Table (n : Nat) := Array (Vector (Option Entry) (n+1))

def get {n : Nat} (table : Table n) (i len : Nat) : Option Entry :=
  table[len]?.bind fun row => if h : i < n+1 then row.get ⟨i,h⟩ else none

def combine (d : Nat → Nat) (i k len : Nat) (a b : Entry) : Entry :=
  ⟨.join a.plan b.plan, a.score + b.score + d i * d (i+k) * d (i+len)⟩

def candidates {n : Nat} (d : Nat → Nat) (table : Table n) (i len : Nat) : List Entry :=
  (List.range len).filterMap fun k => if 0 < k then do
    let a ← get table i k
    let b ← get table (i+k) (len-k)
    some (combine d i k len a b)
  else none

def choose {n : Nat} (d : Nat → Nat) (table : Table n) (i len : Nat) : Option Entry :=
  if len = 1 then some ⟨.leaf,0⟩ else best (fun _ => true) (candidates d table i len)

/-- The actual dynamic program. One materialized array row per interval length;
each row uses only earlier rows. Stored scores avoid rescoring child trees. -/
def build (d : Nat → Nat) (n : Nat) : Nat → Table n
  | 0 => #[Vector.ofFn (fun _ => none)]
  | fuel+1 =>
    let prev := build d n fuel
    prev.push (Vector.ofFn fun i => if i.val+fuel+1 ≤ n then choose d prev i.val (fuel+1) else none)

theorem table_size (d : Nat → Nat) (n fuel : Nat) : (build d n fuel).size = fuel+1 := by
  induction fuel with
  | zero => rfl
  | succ k ih => simp [build,ih]

private theorem latest (d : Nat → Nat) (n fuel i : Nat) (h : i+fuel+1 ≤ n) :
    get (build d n (fuel+1)) i (fuel+1) = choose d (build d n fuel) i (fuel+1) := by
  have hi : i < n+1 := by omega
  simp only [build, get, Array.getElem?_push, table_size, ite_true, Option.bind_some, hi]
  change (Vector.ofFn (fun j : Fin (n+1) => if j.val+fuel+1 ≤ n then
    choose d (build d n fuel) j.val (fuel+1) else none)).get ⟨i,hi⟩ = _
  rw [show (Vector.ofFn (fun j : Fin (n+1) => if j.val+fuel+1 ≤ n then
    choose d (build d n fuel) j.val (fuel+1) else none)).get ⟨i,hi⟩ =
      (if i+fuel+1 ≤ n then choose d (build d n fuel) i (fuel+1) else none) from Vector.getElem_ofFn hi]
  simp [h]

private theorem earlier (d : Nat → Nat) (n fuel i len : Nat) (h : len ≤ fuel) :
    get (build d n (fuel+1)) i len = get (build d n fuel) i len := by
  have hn : len ≠ fuel+1 := by omega
  simp [build, get, Array.getElem?_push, table_size, hn]

/-- Specification includes score fidelity and global optimality over every
binary parenthesization of the interval. -/
def Optimal (d : Nat → Nat) (i len : Nat) (e : Entry) : Prop :=
  e.plan.leaves = len ∧ e.score = cost d i e.plan ∧
  ∀ t : Tree, t.leaves = len → e.score ≤ cost d i t

private theorem candidate_valid {n : Nat} (d : Nat → Nat) (table : Table n) (i len : Nat)
    (hprev : ∀ j k, 0 < k → k < len → j+k ≤ n → ∃ e, get table j k = some e ∧ Optimal d j k e)
    (hi : i+len ≤ n) (e : Entry) (he : e ∈ candidates d table i len) :
    e.plan.leaves = len ∧ e.score = cost d i e.plan := by
  obtain ⟨k,hk,hv⟩ := List.mem_filterMap.mp he
  have hklt := List.mem_range.mp hk
  by_cases hkpos : 0 < k
  · obtain ⟨a,ha,oa⟩ := hprev i k hkpos hklt (by omega)
    obtain ⟨b,hb,ob⟩ := hprev (i+k) (len-k) (by omega) (by omega) (by omega)
    simp only [hkpos, ite_true, ha, hb] at hv
    change some (combine d i k len a b) = some e at hv
    have heq := Option.some.inj hv
    clear hv
    subst e
    have hl := oa.1
    have hr := ob.1
    constructor
    · simp [combine, Tree.leaves, hl, hr]; omega
    · simp only [combine, cost, hl, oa.2.1, ob.2.1, hr]
      rw [show i+k+(len-k) = i+len by omega]
  · simp [hkpos] at hv

private theorem candidate_for_tree {n : Nat} (d : Nat → Nat) (table : Table n) (i len : Nat)
    (hprev : ∀ j k, 0 < k → k < len → j+k ≤ n → ∃ e, get table j k = some e ∧ Optimal d j k e)
    (hi : i+len ≤ n) (hl : 1 < len) (t : Tree) (ht : t.leaves = len) :
    ∃ e ∈ candidates d table i len, e.score ≤ cost d i t := by
  cases t with
  | leaf => simp [Tree.leaves] at ht; omega
  | join l r =>
    have he : l.leaves + r.leaves = len := ht
    have lp := leaves_pos l
    have rp := leaves_pos r
    obtain ⟨a,ha,oa⟩ := hprev i l.leaves lp (by omega) (by omega)
    obtain ⟨b,hb,ob⟩ := hprev (i+l.leaves) r.leaves rp (by omega) (by omega)
    have hsub : len-l.leaves = r.leaves := by omega
    refine ⟨combine d i l.leaves len a b, ?_, ?_⟩
    · apply List.mem_filterMap.mpr
      exact ⟨l.leaves, List.mem_range.mpr (by omega), by simp [lp, ha, hsub, hb]⟩
    · simp only [combine, cost]
      have haa := oa.2.2 l rfl
      have hbb := ob.2.2 r rfl
      rw [show i+len = i+l.leaves+r.leaves by omega]
      omega

private def leftTree : Nat → Tree
  | 0 => .leaf
  | k+1 => .join (leftTree k) .leaf

private theorem leftTree_len (k : Nat) : (leftTree k).leaves = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [leftTree, Tree.leaves, ih]

private theorem choose_optimal {n : Nat} (d : Nat → Nat) (table : Table n) (i len : Nat)
    (hprev : ∀ j k, 0 < k → k < len → j+k ≤ n → ∃ e, get table j k = some e ∧ Optimal d j k e)
    (hi : i+len ≤ n) (hp : 0 < len) : ∃ e, choose d table i len = some e ∧ Optimal d i len e := by
  by_cases h : len = 1
  · subst len
    refine ⟨⟨.leaf,0⟩, rfl, rfl, rfl, ?_⟩
    intro t ht
    exact Nat.zero_le _
  · have hl : 1 < len := by omega
    have hw : (leftTree (len-1)).leaves = len := by rw [leftTree_len]; omega
    obtain ⟨w,hw,_⟩ := candidate_for_tree d table i len hprev hi hl _ hw
    cases hb : best (fun _ : Tree => true) (candidates d table i len) with
    | none =>
      have hf := (best_none _ _).mp hb w hw
      simp at hf
    | some e =>
      refine ⟨e, by simp [choose,h,hb], ?_⟩
      have hm := (best_valid _ _ _ hb).1
      obtain ⟨hs,hc⟩ := candidate_valid d table i len hprev hi e hm
      refine ⟨hs,hc,?_⟩
      intro t ht
      obtain ⟨u,hu,huc⟩ := candidate_for_tree d table i len hprev hi hl t ht
      exact Nat.le_trans (best_min _ _ _ hb u hu rfl) huc

/-- All valid subchains stored by the actual bottom-up table are optimal. -/
theorem table_optimal (d : Nat → Nat) (n fuel i len : Nat) (hp : 0 < len)
    (hf : len ≤ fuel) (hi : i+len ≤ n) : ∃ e, get (build d n fuel) i len = some e ∧ Optimal d i len e := by
  induction fuel generalizing i len with
  | zero => omega
  | succ f ih =>
    by_cases h : len = f+1
    · subst len
      rw [latest d n f i hi]
      apply choose_optimal d (build d n f) i (f+1) _ hi hp
      intro j k hk hlt hj
      exact ih j k hk (by omega) hj
    · rw [earlier d n f i len (by omega)]
      exact ih i len hp (by omega) hi

/-- The caller supplies n+1 dimensions of a nonempty chain; no exponential
parenthesization enumeration is needed. Empty chains return none. -/
def plan (d : Nat → Nat) (n : Nat) : Option Entry := get (build d n n) 0 n

theorem plan_optimal (d : Nat → Nat) (n : Nat) (h : 0 < n) :
    ∃ e, plan d n = some e ∧ Optimal d 0 n e := table_optimal d n n 0 n h (by omega) (by omega)

#eval do
  let ds := #[30,35,15,5,10,20,25]
  let some e := plan (fun i => ds[i]!) 6 | throw (IO.userError "missing optimal plan")
  unless e.score == 15125 do throw (IO.userError "classical six-matrix cost")
  let some e := plan (fun _ => 3) 20 | throw (IO.userError "twenty matrix plan")
  unless e.score == 19*27 do throw (IO.userError "equal dims cost")
  unless (plan (fun _ => 3) 0).isNone do throw (IO.userError "empty chain")
  IO.println "PASS arbitrary-length dynamic matrix chain planner fixtures"

end AxiomADResearch.OptimalChain
