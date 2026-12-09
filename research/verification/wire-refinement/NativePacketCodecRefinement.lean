import Aeneas

namespace AxiomADResearch.NativePacketCodecRefinement
open Aeneas Aeneas.Std
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

structure GroupSpec where
  shape : Nat
  words : List U64
  active : Bool
  direction : List U64

structure PublicRequest where
  inputs : List GroupSpec
  literals : List GroupSpec
  ops : List (List Nat)
  output : Nat
  reuse : Bool
  toleranceNum : Nat
  toleranceDen : Nat

structure Packet where
  request : PublicRequest
  observed : List U64


def asWord (n : Nat) : Option U64 :=
  if h : n < 2^UScalarTy.U64.numBits then some (U64.ofNatCore n h) else none


def GroupSpec.valid (g : GroupSpec) : Bool :=
  (g.shape == 0 && g.words.length == 1 || g.shape == 1 && g.words.length > 0) &&
  (if g.active then g.direction.length == g.words.length else g.direction.isEmpty)

def GroupSpec.code (g : GroupSpec) : List Nat :=
  [g.shape,g.words.length,if g.active then 1 else 0] ++
    g.words.map (·.val) ++ g.direction.map (·.val)

def PublicRequest.groups (r : PublicRequest) := r.inputs ++ r.literals

def PublicRequest.flat (r : PublicRequest) := r.groups.flatMap (·.words)

def PublicRequest.directions (r : PublicRequest) :=
  r.groups.flatMap fun g => if g.active then g.direction else List.replicate g.words.length 0#u64

def PublicRequest.tolerance (r : PublicRequest) : ℚ := (r.toleranceNum : ℚ)/r.toleranceDen

def activeSlots (start : Nat) (gs : List GroupSpec) : List Nat :=
  match gs with
  | [] => []
  | g::rest => (if g.active then (List.range g.words.length).map (start+·) else []) ++ activeSlots (start+g.words.length) rest

def PublicRequest.projection (r : PublicRequest) : List Nat :=
  let a := activeSlots 0 r.inputs
  [0] ++ a.map (2+·) ++ a.map (fun j => 2+(r.flat.length+3)+j)

def encode (p : Packet) : List Nat :=
  let r := p.request
  [1,r.inputs.length,r.literals.length,r.ops.length,r.output,if r.reuse then 1 else 0,
    r.toleranceNum,r.toleranceDen] ++ r.groups.flatMap GroupSpec.code ++ r.ops.flatten ++
    [p.observed.length] ++ p.observed.map (·.val)

def takeExact (n : Nat) (xs : List Nat) : Option (List Nat × List Nat) :=
  if n ≤ xs.length then some (xs.take n,xs.drop n) else none

def readGroup (xs : List Nat) : Option (GroupSpec × List Nat) := do
  match xs with
  | s::n::a::rest =>
    if n == 0 || n > 24 || a > 1 then none else
      let (ws,tail) ← takeExact n rest
      let (ds,tail) ← takeExact (if a == 1 then n else 0) tail
      let words ← ws.mapM asWord
      let directions ← ds.mapM asWord
      let g : GroupSpec := ⟨s,words,a == 1,directions⟩
      if g.valid then some (g,tail) else none
  | _ => none

def readGroups : Nat → List Nat → Option (List GroupSpec × List Nat)
  | 0,xs => some ([],xs)
  | n+1,xs => do
    let (g,tail) ← readGroup xs
    let (gs,rest) ← readGroups n tail
    some (g::gs,rest)

def readOps : Nat → List Nat → Option (List (List Nat) × List Nat)
  | 0,xs => some ([],xs)
  | n+1,a::b::c::xs => do
    let (rs,tail) ← readOps n xs
    some ([a,b,c]::rs,tail)
  | _+1,_ => none

def decodeUnchecked (xs : List Nat) : Option Packet := do
  match xs with
  | 1::ni::nl::no::o::reuse::tn::td::rest =>
    if ni+nl > 24 || no > 12 || reuse > 1 || td == 0 then none else
      let (inputs,rest) ← readGroups ni rest
      let (literals,rest) ← readGroups nl rest
      let (ops,rest) ← readOps no rest
      match rest with
      | n::ws =>
        if ws.length != n || n > 49 then none else
          let observed ← ws.mapM asWord
          some ⟨⟨inputs,literals,ops,o,reuse == 1,tn,td⟩,observed⟩
      | _ => none
  | _ => none

/-- Canonical equality rejects trailing fields, ambiguous group layouts,
    truncated words and any alternate representation of a parsed packet. -/
def decode (xs : List Nat) : Option Packet := do
  let p ← decodeUnchecked xs
  if encode p = xs then some p else none

theorem word_decode_value (n : Nat) (w : U64) (h : asWord n = some w) : w.val = n := by
  unfold asWord at h
  split at h
  next hn =>
    cases h
    rfl
  next _ => contradiction

theorem word_decode_roundtrip (w : U64) : asWord w.val = some w := by
  unfold asWord
  split
  next h =>
    congr 1
  next h =>
    exact False.elim (h w.hBounds)

theorem word_list_roundtrip (ws : List U64) : (ws.map (·.val)).mapM asWord = some ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [word_decode_roundtrip, ih]

theorem word_list_decode_values (ns : List Nat) (ws : List U64) (h : ns.mapM asWord = some ws) : ws.map (·.val) = ns := by
  induction ns generalizing ws with
  | nil => simp at h; subst ws; rfl
  | cons n ns ih =>
    cases hw : asWord n with
    | none => simp [List.mapM_cons, hw] at h
    | some w =>
      cases hs : ns.mapM asWord with
      | none => simp [List.mapM_cons, hw, hs] at h
      | some tail =>
        simp [List.mapM_cons, hw, hs] at h
        subst ws
        simp [word_decode_value n w hw, ih tail hs]

theorem take_exact_sound (n : Nat) (xs ys zs : List Nat) (h : takeExact n xs = some (ys,zs)) :
  ys.length = n ∧ ys ++ zs = xs := by
  unfold takeExact at h
  split at h
  next hn =>
    cases h
    exact ⟨by simp [List.length_take, Nat.min_eq_left hn], List.take_append_drop _ _⟩
  next _ => contradiction

theorem take_exact_append (xs ys : List Nat) : takeExact xs.length (xs ++ ys) = some (xs,ys) := by
  simp [takeExact]

theorem take_exact_reject (n : Nat) (xs : List Nat) (h : xs.length < n) : takeExact n xs = none := by
  simp [takeExact, Nat.not_le.mpr h]

theorem read_ops_sound (n : Nat) (xs : List Nat) (rows : List (List Nat)) (tail : List Nat)
(h : readOps n xs = some (rows,tail)) :
  rows.length = n ∧ (∀ r ∈ rows, r.length = 3) ∧ rows.flatten ++ tail = xs := by
  induction n generalizing xs rows tail with
  | zero =>
    simp [readOps] at h
    obtain ⟨h₁,h₂⟩ := h
    subst rows; subst tail
    simp
  | succ n ih =>
    cases xs with
    | nil => simp [readOps] at h
    | cons a xs =>
      cases xs with
      | nil => simp [readOps] at h
      | cons b xs =>
        cases xs with
        | nil => simp [readOps] at h
        | cons c xs =>
          simp only [readOps] at h
          cases hr : readOps n xs with
          | none => simp [hr] at h
          | some p =>
            rcases p with ⟨rs,rest⟩
            simp [hr] at h
            obtain ⟨he,hf⟩ := h
            subst rows; subst tail
            obtain ⟨hl,ha,hx⟩ := ih xs rs rest hr
            simp [hl,hx]
            exact ha

theorem read_ops_complete (rows : List (List Nat)) (tail : List Nat) (h : ∀ r ∈ rows, r.length = 3) :
  readOps rows.length (rows.flatten ++ tail) = some (rows,tail) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have hr := h row (by simp)
    have hs : ∀ r ∈ rows, r.length = 3 := fun r hm => h r (by simp [hm])
    obtain ⟨a,b,c,he⟩ : ∃ a b c, row = [a,b,c] := by
      cases row with
      | nil => simp at hr
      | cons a row =>
        cases row with
        | nil => simp at hr
        | cons b row =>
          cases row with
          | nil => simp at hr
          | cons c row =>
            have hz : row = [] := by simpa using hr
            exact ⟨a,b,c,by simp [hz]⟩
    subst row
    simp [readOps, ih hs]

theorem group_valid_width (g : GroupSpec) (h : g.valid = true) : 0 < g.words.length := by
  unfold GroupSpec.valid at h; simp at h; omega

theorem group_valid_active (g : GroupSpec) (h : g.valid = true) (ha : g.active = true) : g.direction.length = g.words.length := by
  simp [GroupSpec.valid, ha] at h; exact h.2

theorem group_valid_inactive (g : GroupSpec) (h : g.valid = true) (ha : g.active = false) : g.direction = [] := by
  simp [GroupSpec.valid, ha] at h; exact h.2

theorem group_code_length (g : GroupSpec) : g.code.length = 3 + g.words.length + g.direction.length := by
  simp [GroupSpec.code]; omega

theorem read_group_complete (g : GroupSpec) (tail : List Nat) (hv : g.valid = true) (hm : g.words.length ≤ 24) :
  readGroup (g.code ++ tail) = some (g,tail) := by
  have hp := group_valid_width g hv
  rcases g with ⟨s,ws,a,ds⟩
  change 0 < ws.length at hp
  change ws.length ≤ 24 at hm
  cases a with
  | false =>
    have hd : ds = [] := group_valid_inactive ⟨s,ws,false,ds⟩ hv rfl
    subst ds
    have ht := take_exact_append (ws.map (·.val)) tail
    rw [List.length_map] at ht
    have ht0 : takeExact 0 tail = some ([],tail) := by simp [takeExact]
    simp [GroupSpec.code, List.append_assoc, readGroup, Nat.ne_of_gt hp, Nat.not_lt.mpr hm, ht, ht0, ← List.mapM_map, word_list_roundtrip, hv]
  | true =>
    have hd : ds.length = ws.length := group_valid_active ⟨s,ws,true,ds⟩ hv rfl
    have ht := take_exact_append (ws.map (·.val)) (ds.map (·.val) ++ tail)
    rw [List.length_map] at ht
    have ht2 := take_exact_append (ds.map (·.val)) tail
    rw [List.length_map,hd] at ht2
    change readGroup (s::ws.length::1::(ws.map (·.val) ++ ds.map (·.val) ++ tail)) = _
    rw [List.append_assoc]
    simp [readGroup, Nat.ne_of_gt hp, Nat.not_lt.mpr hm, ht, ht2, ← List.mapM_map, word_list_roundtrip, hv]

theorem read_group_sound (xs : List Nat) (g : GroupSpec) (tail : List Nat) (h : readGroup xs = some (g,tail)) :
  g.valid = true ∧ g.words.length ≤ 24 ∧ g.code ++ tail = xs := by
  cases xs with
  | nil => simp [readGroup] at h
  | cons s xs =>
    cases xs with
    | nil => simp [readGroup] at h
    | cons n xs =>
      cases xs with
      | nil => simp [readGroup] at h
      | cons a rest =>
        simp only [readGroup] at h
        split at h
        next _ => contradiction
        next hc =>
          have hlim : n ≠ 0 ∧ n ≤ 24 ∧ a ≤ 1 := by simpa using hc
          cases hw : takeExact n rest with
          | none => simp [hw] at h
          | some p =>
            obtain ⟨ws,mid⟩ := p
            have ⟨hwn,hwrest⟩ := take_exact_sound n rest ws mid hw
            rw [hw] at h
            change (do let (ds,last) ← takeExact (if a == 1 then n else 0) mid; let words ← ws.mapM asWord; let dirs ← ds.mapM asWord; let q : GroupSpec := ⟨s,words,a == 1,dirs⟩; if q.valid then some (q,last) else none) = some (g,tail) at h
            cases hd : takeExact (if a == 1 then n else 0) mid with
            | none => rw [hd] at h; contradiction
            | some p =>
              obtain ⟨ds,last⟩ := p
              have ⟨_,hdmid⟩ := take_exact_sound _ mid ds last hd
              rw [hd] at h
              change (do let words ← ws.mapM asWord; let dirs ← ds.mapM asWord; let q : GroupSpec := ⟨s,words,a == 1,dirs⟩; if q.valid then some (q,last) else none) = some (g,tail) at h
              cases hws : ws.mapM asWord with
              | none => simp [hws] at h
              | some words =>
                rw [hws] at h
                change (do let dirs ← ds.mapM asWord; let q : GroupSpec := ⟨s,words,a == 1,dirs⟩; if q.valid then some (q,last) else none) = some (g,tail) at h
                cases hds : ds.mapM asWord with
                | none => simp [hds] at h
                | some dirs =>
                  rw [hds] at h
                  let q : GroupSpec := ⟨s,words,a == 1,dirs⟩
                  change (if q.valid then some (q,last) else none) = some (g,tail) at h
                  split at h
                  next hv =>
                    have hwc := word_list_decode_values ws words hws
                    have hdc := word_list_decode_values ds dirs hds
                    have hlen : words.length = n := by simpa [List.length_map, hwn] using congrArg List.length hwc
                    obtain ⟨he,hf⟩ := Option.some.inj h |> Prod.mk.inj
                    subst g; subst tail
                    refine ⟨hv,by change words.length ≤ 24; omega,?_⟩
                    have ha : (if a == 1 then 1 else 0) = a := by
                      have ha' : a = 0 ∨ a = 1 := by omega
                      rcases ha' with rfl | rfl <;> decide
                    change [s,words.length,(if a == 1 then 1 else 0)] ++ words.map (·.val) ++ dirs.map (·.val) ++ last = _
                    rw [hlen,ha,hwc,hdc,List.append_assoc,List.append_assoc,hdmid,hwrest]
                    rfl
                  next _ => contradiction

theorem read_groups_complete (gs : List GroupSpec) (tail : List Nat)
(h : ∀ g ∈ gs, g.valid = true ∧ g.words.length ≤ 24) :
  readGroups gs.length (gs.flatMap GroupSpec.code ++ tail) = some (gs,tail) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hv,hm⟩ := h g (by simp)
    have hr : ∀ x ∈ gs, x.valid = true ∧ x.words.length ≤ 24 := fun x hx => h x (by simp [hx])
    simp [readGroups, List.append_assoc, read_group_complete g _ hv hm, ih hr]

theorem read_groups_sound (n : Nat) (xs : List Nat) (gs : List GroupSpec) (tail : List Nat)
(h : readGroups n xs = some (gs,tail)) :
  gs.length = n ∧ (∀ g ∈ gs, g.valid = true ∧ g.words.length ≤ 24) ∧ gs.flatMap GroupSpec.code ++ tail = xs := by
  induction n generalizing xs gs tail with
  | zero =>
    simp [readGroups] at h
    obtain ⟨ha,hb⟩ := h
    subst gs; subst tail; simp
  | succ n ih =>
    simp only [readGroups] at h
    cases hg : readGroup xs with
    | none => simp [hg] at h
    | some pair =>
      rcases pair with ⟨g,rest⟩
      cases ht : readGroups n rest with
      | none => simp [hg,ht] at h
      | some pair =>
        rcases pair with ⟨more,last⟩
        simp [hg,ht] at h
        obtain ⟨ha,hb⟩ := h
        subst gs; subst tail
        obtain ⟨hv,hm,hx⟩ := read_group_sound xs g rest hg
        obtain ⟨hl,hall,he⟩ := ih rest more last ht
        simp [hl,hv,hm,hall,List.append_assoc,he,hx]
        exact hall

theorem active_slots_append (n : Nat) (xs ys : List GroupSpec) :
  activeSlots n (xs ++ ys) = activeSlots n xs ++ activeSlots (n + (xs.flatMap GroupSpec.words).length) ys := by
  induction xs generalizing n with
  | nil => simp [activeSlots]
  | cons g xs ih => simp [activeSlots, ih, List.append_assoc, Nat.add_assoc]

theorem active_slots_length (n : Nat) (gs : List GroupSpec) :
  (activeSlots n gs).length = ((gs.filter (·.active)).flatMap GroupSpec.words).length := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih => cases ha : g.active <;> simp [activeSlots,ha,ih]

theorem active_slots_bounds (n : Nat) (gs : List GroupSpec) (i : Nat) (h : i ∈ activeSlots n gs) :
  n ≤ i ∧ i < n + (gs.flatMap GroupSpec.words).length := by
  induction gs generalizing n with
  | nil => simp [activeSlots] at h
  | cons g gs ih =>
    simp only [activeSlots,List.mem_append] at h
    simp only [List.flatMap_cons,List.length_append]
    rcases h with h | h
    · split at h
      next ha =>
        obtain ⟨j,hj,he⟩ := List.mem_map.mp h
        have hj' := List.mem_range.mp hj
        omega
      next _ => simp at h
    · have hb := ih (n+g.words.length) h
      omega

theorem active_slots_nodup (n : Nat) (gs : List GroupSpec) : (activeSlots n gs).Nodup := by
  induction gs generalizing n with
  | nil => simp [activeSlots]
  | cons g gs ih =>
    cases ha : g.active with
    | false => simpa [activeSlots,ha] using ih (n+g.words.length)
    | true =>
      simp only [activeSlots,ha,ite_true,List.nodup_append]
      refine ⟨?_,ih _,?_⟩
      · exact List.Nodup.map (fun _ _ h => Nat.add_left_cancel h) (List.nodup_range)
      · intro a ha b hb he
        obtain ⟨j,hj,hje⟩ := List.mem_map.mp ha
        have hj' := List.mem_range.mp hj
        have hb' := active_slots_bounds (n+g.words.length) gs b hb
        omega

theorem directions_length (r : PublicRequest) (h : ∀ g ∈ r.groups, g.valid = true) : r.directions.length = r.flat.length := by
  have aux (gs : List GroupSpec) (hh : ∀ g ∈ gs, g.valid = true) :
      (gs.flatMap fun g => if g.active then g.direction else List.replicate g.words.length 0#u64).length = (gs.flatMap GroupSpec.words).length := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      have hv := hh g (by simp)
      have hs : ∀ x ∈ gs, x.valid = true := fun x hx => hh x (by simp [hx])
      cases ha : g.active with
      | false => simp [ha,ih hs]
      | true => simp [ha,group_valid_active g hv ha,ih hs]
  exact aux r.groups h

theorem projection_length (r : PublicRequest) : r.projection.length = 1 + 2 * ((r.inputs.filter (·.active)).flatMap GroupSpec.words).length := by
  simp [PublicRequest.projection,active_slots_length]; omega

theorem decode_encode_complete (p : Packet)
(hg : ∀ g ∈ p.request.groups, g.valid = true ∧ g.words.length ≤ 24)
(hn : p.request.inputs.length + p.request.literals.length ≤ 24)
(ho : p.request.ops.length ≤ 12)
(hr : ∀ row ∈ p.request.ops, row.length = 3)
(ht : p.request.toleranceDen ≠ 0)
(hw : p.observed.length ≤ 49) : decode (encode p) = some p := by
  have hi : ∀ g ∈ p.request.inputs, g.valid = true ∧ g.words.length ≤ 24 := fun g h => hg g (by simp [PublicRequest.groups,h])
  have hl : ∀ g ∈ p.request.literals, g.valid = true ∧ g.words.length ≤ 24 := fun g h => hg g (by simp [PublicRequest.groups,h])
  rcases p with ⟨⟨ins,lits,ops,o,reuse,tn,td⟩,ws⟩
  have hn' : ¬ 24 < ins.length + lits.length := Nat.not_lt.mpr hn
  have ho' : ¬ 12 < ops.length := Nat.not_lt.mpr ho
  have hw' : ¬ 49 < ws.length := Nat.not_lt.mpr hw
  cases reuse <;> simp_all [decode,decodeUnchecked,encode,PublicRequest.groups,List.flatMap_append,List.append_assoc,read_groups_complete,read_ops_complete,word_list_roundtrip, ← List.mapM_map] <;>
    simp [Nat.not_lt.mpr hn, Nat.not_lt.mpr ho, Nat.not_lt.mpr hw]

end AxiomADResearch.NativePacketCodecRefinement
