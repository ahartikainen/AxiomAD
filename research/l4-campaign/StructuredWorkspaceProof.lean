import StructuredWorkspace
import ExpansionLoops
open Aeneas Aeneas.Std Result ControlFlow structured_workspace

namespace AxiomAD.L4Campaign.StructuredWorkspace
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev VecT := alloc.vec.Vec

private theorem limit_val : LIMIT.val = 1048576 := by simp [LIMIT]

def seedAdmitted (total selected : Nat) : Prop :=
  0 < total ∧ total ≤ 1048576 ∧ selected < total

def seedAt {T : Type} (selected : Nat) (weight zero : T) (j : Nat) : T :=
  if j = selected then weight else zero

def seedPost {T : Type} (total selected : Nat) (weight zero : T) (out : Option (VecT T)) : Prop :=
  match out with
  | none => ¬ seedAdmitted total selected
  | some seeds => seedAdmitted total selected ∧ seeds.length = total ∧
      ∀ j, j < total → seeds.val[j]? = some (seedAt selected weight zero j)

private theorem seed_loop_spec {T : Type} (total selected : Usize) (weight zero : T)
    (ha : seedAdmitted total.val selected.val) :
    selected_seed_loop total selected weight zero (alloc.vec.Vec.new T) 0#usize ⦃ seeds =>
      seeds.length = total.val ∧ ∀ j, j < total.val → seeds.val[j]? = some (seedAt selected.val weight zero j) ⦄ := by
  obtain ⟨_,hmax,_⟩ := ha
  unfold selected_seed_loop
  apply loop.spec_decr_nat (fun p : VecT T × Usize => total.val-p.2.val)
    (fun p => p.2.val ≤ total.val ∧ p.1.length = p.2.val ∧
      ∀ j, j < p.2.val → p.1.val[j]? = some (seedAt selected.val weight zero j)) _ _ _ ?_ ?_
  · rintro ⟨seeds,i⟩ ⟨hi,hl,hprev⟩
    dsimp only at hi hl hprev ⊢
    unfold selected_seed_loop.body
    split
    next h =>
      have hb : i.val < total.val := by scalar_tac
      split
      next hsel =>
        have hselected : i.val = selected.val := by rw [hsel]
        apply WP.spec_bind (alloc.vec.Vec.push_spec seeds weight (by scalar_tac))
        intro next hn
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        intro i' hi'
        have he : i'.val = i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_,?_⟩,by omega⟩
        · change next.val.length = i'.val
          rw [hn,List.length_append,List.length_singleton,show seeds.val.length = i.val from hl,he]
        · intro j hj
          rw [hn]
          by_cases hj' : j < i.val
          · rw [List.getElem?_append_left (by change seeds.val.length = i.val at hl; omega)]
            exact hprev j hj'
          · have eq : j = i.val := by omega
            subst j
            rw [List.getElem?_append_right (by change seeds.val.length = i.val at hl; omega)]
            simp [show seeds.val.length = i.val from hl,seedAt,hselected]
      next hsel =>
        have hselected : i.val ≠ selected.val := by scalar_tac
        apply WP.spec_bind (alloc.vec.Vec.push_spec seeds zero (by scalar_tac))
        intro next hn
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        intro i' hi'
        have he : i'.val = i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,?_,?_⟩,by omega⟩
        · change next.val.length = i'.val
          rw [hn,List.length_append,List.length_singleton,show seeds.val.length = i.val from hl,he]
        · intro j hj
          rw [hn]
          by_cases hj' : j < i.val
          · rw [List.getElem?_append_left (by change seeds.val.length = i.val at hl; omega)]
            exact hprev j hj'
          · have eq : j = i.val := by omega
            subst j
            rw [List.getElem?_append_right (by change seeds.val.length = i.val at hl; omega)]
            simp [show seeds.val.length = i.val from hl,seedAt,hselected]
    next h =>
      have he : i.val = total.val := by scalar_tac
      apply (WP.spec_ok _).mpr
      exact ⟨hl.trans he,fun j hj => hprev j (by omega)⟩
  · refine ⟨Nat.zero_le _,rfl,?_⟩
    intro j hj
    scalar_tac

theorem selected_seed_spec {T : Type} (copy : core.marker.Copy T)
    (total selected : Usize) (weight zero : T) :
    selected_seed copy total selected weight zero ⦃ out => seedPost total.val selected.val weight zero out ⦄ := by
  unfold selected_seed
  split
  next h => simp [seedPost,seedAdmitted,h]
  next h =>
    have hp : 0 < total.val := by scalar_tac
    split
    next h => simp [seedPost,seedAdmitted,← limit_val]; scalar_tac
    next h =>
      have hb : total.val ≤ 1048576 := by rw [← limit_val]; scalar_tac
      split
      next h => simp [seedPost,seedAdmitted]; scalar_tac
      next h =>
        have hs : selected.val < total.val := by scalar_tac
        have ha : seedAdmitted total.val selected.val := ⟨hp,hb,hs⟩
        apply WP.spec_bind (seed_loop_spec total selected weight zero ha)
        intro seeds hseed
        exact (WP.spec_ok _).mpr ⟨ha,hseed⟩

-- Independent mathematical prefix sum, not a call to the native allocator.
def boundary (sizes : List Nat) (base j : Nat) : Nat := base + (sizes.take j).sum

private theorem boundary_step (sizes : List Nat) (base j size : Nat)
    (h : sizes[j]? = some size) : boundary sizes base (j+1) = boundary sizes base j + size := by
  simp [boundary,List.take_add_one,h,List.sum_append,Nat.add_assoc]

private theorem boundary_le_total (sizes : List Nat) (base j : Nat) :
    boundary sizes base j ≤ base + sizes.sum := by
  have h := congrArg List.sum (List.take_append_drop j sizes)
  rw [List.sum_append] at h
  unfold boundary
  omega

def arenaAdmitted (sizes : List Nat) (base limit : Nat) : Prop :=
  limit ≤ 1048576 ∧ base ≤ limit ∧ sizes.length < 1048576 ∧ base + sizes.sum ≤ limit

def arenaPost (sizes : List Nat) (base limit : Nat) (out : Option (VecT Usize)) : Prop :=
  match out with
  | none => ¬ arenaAdmitted sizes base limit
  | some ends => arenaAdmitted sizes base limit ∧ ends.length = sizes.length+1 ∧
      ∀ j, j ≤ sizes.length → (ends.val[j]?).map (fun x : Usize => x.val) = some (boundary sizes base j)

private theorem arena_loop_spec (sizes : Slice Usize) (base limit : Usize)
    (hlimit : limit.val ≤ 1048576) (hbase : base.val ≤ limit.val) (hlen : sizes.length < 1048576)
    (ends : VecT Usize) (hends : ends.val = [base]) :
    arena_boundaries_loop sizes limit ends base 0#usize ⦃ out =>
      arenaPost (sizes.val.map (fun x : Usize => x.val)) base.val limit.val out ⦄ := by
  let ns := sizes.val.map (fun x : Usize => x.val)
  have hns : ns.length = sizes.length := by simp [ns,Slice.length]
  unfold arena_boundaries_loop
  apply loop.spec_decr_nat (fun p : VecT Usize × Usize × Usize => sizes.length-p.2.2.val)
    (fun p => p.2.2.val ≤ sizes.length ∧ p.2.1.val ≤ limit.val ∧
      p.2.1.val = boundary ns base.val p.2.2.val ∧ p.1.length = p.2.2.val+1 ∧
      ∀ j, j ≤ p.2.2.val → (p.1.val[j]?).map (fun x : Usize => x.val) = some (boundary ns base.val j)) _ _ _ ?_ ?_
  · rintro ⟨ends',cursor,i⟩ ⟨hi,hcur,hprefix,hl,hprev⟩
    dsimp only at hi hcur hprefix hl hprev ⊢
    unfold arena_boundaries_loop.body
    dsimp only
    split
    next h =>
      have hb : i.val < sizes.length := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec sizes i hb)
      intro size hs
      have hsi : sizes.val[i.val]? = some size := by rw [List.getElem?_eq_getElem hb,← hs]
      have hni : ns[i.val]? = some size.val := by simp [ns,List.getElem?_map,hsi]
      have hstep := boundary_step ns base.val i.val size.val hni
      apply WP.spec_bind (Usize.sub_spec (x := limit) (y := cursor) (by scalar_tac))
      intro remaining hr
      split
      next h =>
        apply (WP.spec_ok _).mpr
        intro ha
        have hbad : limit.val < cursor.val+size.val := by scalar_tac
        have ht := boundary_le_total ns base.val (i.val+1)
        rw [hstep,← hprefix] at ht
        have htotal : base.val + ns.sum ≤ limit.val := ha.2.2.2
        omega
      next h =>
        have hroom : cursor.val+size.val ≤ limit.val := by scalar_tac
        apply WP.spec_bind (Usize.add_spec (x := cursor) (y := size) (by scalar_tac))
        intro next hn
        have hn' : next.val = cursor.val+size.val := by scalar_tac
        apply WP.spec_bind (alloc.vec.Vec.push_spec ends' next (by scalar_tac))
        intro ends'' he
        apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        intro i' hi'
        have hnxt : i'.val = i.val+1 := by scalar_tac
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by omega,by omega,?_,?_,?_⟩,by omega⟩
        · rw [hnxt,hstep,← hprefix,hn']
        · change ends''.val.length = i'.val+1
          rw [he,List.length_append,List.length_singleton,show ends'.val.length = i.val+1 from hl,hnxt]
        · intro j hj
          rw [he]
          by_cases hji : j ≤ i.val
          · rw [List.getElem?_append_left (by change ends'.val.length = i.val+1 at hl; omega)]
            exact hprev j hji
          · have hje : j = i.val+1 := by omega
            subst j
            rw [List.getElem?_append_right (by change ends'.val.length = i.val+1 at hl; omega)]
            simp [show ends'.val.length = i.val+1 from hl,hstep,← hprefix,hn']
    next h =>
      have he : i.val = sizes.length := by scalar_tac
      have htotal : cursor.val = base.val + ns.sum := by
        rw [hprefix,he,← hns,boundary,List.take_length]
      apply (WP.spec_ok _).mpr
      change arenaAdmitted ns base.val limit.val ∧ ends'.length = ns.length+1 ∧ _
      refine ⟨⟨hlimit,hbase,by omega,by omega⟩,by omega,?_⟩
      intro j hj
      change j ≤ ns.length at hj
      exact hprev j (by omega)
  · refine ⟨Nat.zero_le _,hbase,by simp [boundary],?_,?_⟩
    · change ends.val.length = 1
      rw [hends]; rfl
    · intro j hj
      have he : j = 0 := by scalar_tac
      subst j
      simp [hends,boundary]

theorem arena_boundaries_spec (sizes : Slice Usize) (base limit : Usize) :
    arena_boundaries sizes base limit ⦃ out => arenaPost (sizes.val.map (fun x : Usize => x.val)) base.val limit.val out ⦄ := by
  unfold arena_boundaries
  dsimp only
  split
  next h =>
    apply (WP.spec_ok _).mpr
    intro ha
    have hh := ha.1
    rw [← limit_val] at hh
    scalar_tac
  next h =>
    have hlimit : limit.val ≤ 1048576 := by rw [← limit_val]; scalar_tac
    split
    next h =>
      apply (WP.spec_ok _).mpr
      intro ha
      have hh := ha.2.1
      scalar_tac
    next h =>
      have hbase : base.val ≤ limit.val := by scalar_tac
      split
      next h =>
        apply (WP.spec_ok _).mpr
        intro ha
        have hh := ha.2.2.1
        rw [List.length_map,← limit_val] at hh
        scalar_tac
      next h =>
        have hlen : sizes.length < 1048576 := by rw [← limit_val]; scalar_tac
        apply WP.spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) base (by change 0 < Usize.max; scalar_tac))
        intro ends hends
        apply arena_loop_spec sizes base limit hlimit hbase hlen ends
        rw [hends]
        rfl

end AxiomAD.L4Campaign.StructuredWorkspace

namespace AxiomAD.L4Campaign.StructuredWorkspace
open AxiomAD.L4Campaign.ExpansionLoops
set_option autoImplicit false
set_option maxHeartbeats 1500000

def decodeSd : SdOp → Op
  | .Div a b => .div a.val b.val
  | .Sub a b => .sub a.val b.val
  | .Square a => .square a.val
  | .Add a b => .add a.val b.val
  | .Sqrt a => .sqrt a.val

noncomputable def sdPrefix (n i : Nat) : List Op :=
  [.div (2*n) n] ++ sdSquares n i

noncomputable def sdTailRef (n : Nat) : List Op :=
  sdPrefix n n ++ [.div (ssAt n (n-1)) (n+1), .sqrt (varianceAt n)]

def sdAdmitted (n : Nat) : Prop := 2 ≤ n ∧ 5*n+3 ≤ 1048576

noncomputable def sdTailPost (n : Nat) (out : Option (VecT SdOp × Usize)) : Prop :=
  match out with
  | none => ¬ sdAdmitted n
  | some (code, index) => sdAdmitted n ∧ code.val.map decodeSd = sdTailRef n ∧ index.val = sdAt n

private theorem sd_loop_spec (n mean : Usize) (code : VecT SdOp)
    (ha : sdAdmitted n.val) (hm : mean.val = sdBase n.val-1)
    (hc : code.val.map decodeSd = sdPrefix n.val 0) :
    sample_sd_tail_loop n mean code 0#usize ⦃ out => out.val.map decodeSd = sdPrefix n.val n.val ⦄ := by
  obtain ⟨hn,hcap⟩ := ha
  unfold sample_sd_tail_loop
  apply loop.spec_decr_nat (fun p : VecT SdOp × Usize => n.val-p.2.val)
    (fun p => p.2.val ≤ n.val ∧ p.1.val.map decodeSd = sdPrefix n.val p.2.val) _ _ _ ?_ ?_
  · rintro ⟨code',i⟩ ⟨hi,hcode⟩
    dsimp only at hi hcode ⊢
    unfold sample_sd_tail_loop.body
    split
    next h =>
      have hb : i.val < n.val := by scalar_tac
      have hlen : code'.val.length = 1+(3*i.val-1) := by
        have hh := congrArg List.length hcode
        simp [sdPrefix,sd_squares_length] at hh
        omega
      apply WP.spec_bind (Usize.mul_spec (x := 2#usize) (y := n) (by scalar_tac))
      intro a ha
      apply WP.spec_bind (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
      intro b hb'
      have hbase : b.val = sdBase n.val := by unfold sdBase; scalar_tac
      have hoff : (if i = 0#usize then ok 0#usize else do
          let t ← 3#usize * i
          t - 1#usize) ⦃ off => off.val = if i.val = 0 then 0 else 3*i.val-1 ⦄ := by
        split
        next h => simp [h]
        next h =>
          have hz : i.val ≠ 0 := by scalar_tac
          apply WP.spec_bind (Usize.mul_spec (x := 3#usize) (y := i) (by scalar_tac))
          intro t ht
          apply WP.spec_mono (Usize.sub_spec (x := t) (y := 1#usize) (by scalar_tac))
          intro off ho
          rw [ite_eq_right hz]
          scalar_tac
      apply WP.spec_bind hoff
      intro off ho
      apply WP.spec_bind (Usize.add_spec (x := b) (y := off) (by split at ho <;> scalar_tac))
      intro center hcenter
      have hcenter' : center.val = centerAt n.val i.val := by
        unfold centerAt
        have hce : center.val = b.val+off.val := by scalar_tac
        rw [hce,hbase,ho]
      apply WP.spec_bind (alloc.vec.Vec.push_spec code' (.Sub i mean) (by scalar_tac))
      intro code1 h1
      apply WP.spec_bind (alloc.vec.Vec.push_spec code1 (.Square center) (by rw [h1,List.length_append,List.length_singleton]; scalar_tac))
      intro code2 h2
      have hmap : code2.val.map decodeSd = sdPrefix n.val i.val ++ [.sub i.val (sdBase n.val-1), .square (centerAt n.val i.val)] := by
        rw [h2,h1,List.map_append,List.map_append,hcode]
        simp [decodeSd,hm,hcenter',List.append_assoc]
      have hcode3 : (if i != 0#usize then do
          let prev ← center - 1#usize
          let sq ← center + 1#usize
          alloc.vec.Vec.push code2 (SdOp.Add prev sq)
        else ok code2) ⦃ out => out.val.map decodeSd = sdPrefix n.val (i.val+1) ⦄ := by
        split
        next h =>
          have hz : 0 < i.val := by scalar_tac
          have hcprev := sd_later_accumulation n.val i.val hz
          have hcb : center.val ≤ 5*n.val := by
            rw [hcenter']; unfold centerAt sdBase; split <;> omega
          have hcp : 0 < center.val := by
            rw [hcenter']; unfold centerAt sdBase; split <;> omega
          apply WP.spec_bind (Usize.sub_spec (x := center) (y := 1#usize) (by scalar_tac))
          intro prev hprev
          apply WP.spec_bind (Usize.add_spec (x := center) (y := 1#usize) (by scalar_tac))
          intro sq hsq
          have hpr : prev.val = ssAt n.val (i.val-1) := by scalar_tac
          have hsq' : sq.val = squareAt n.val i.val := by unfold squareAt; scalar_tac
          apply WP.spec_mono (alloc.vec.Vec.push_spec code2 (.Add prev sq) (by rw [h2,h1]; simp; scalar_tac))
          intro out hout
          rw [hout,List.map_append,hmap]
          simp [sdPrefix,sdSquares,decodeSd,hpr,hsq',Nat.ne_of_gt hz,List.append_assoc]
        next h =>
          have hz : i.val = 0 := by scalar_tac
          apply (WP.spec_ok _).mpr
          rw [hmap]
          simp [sdPrefix,sdSquares,hz]
      apply WP.spec_bind hcode3
      intro code3 h3
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      intro i' hi'
      have he : i'.val = i.val+1 := by scalar_tac
      apply (WP.spec_ok _).mpr
      dsimp only
      refine ⟨⟨by omega,?_⟩,by omega⟩
      rw [he]; exact h3
    next h =>
      have he : i.val = n.val := by scalar_tac
      apply (WP.spec_ok _).mpr
      change code'.val.map decodeSd = sdPrefix n.val n.val
      simpa only [he] using hcode
  · exact ⟨Nat.zero_le _,hc⟩

theorem sample_sd_tail_spec (n : Usize) :
    sample_sd_tail n ⦃ out => sdTailPost n.val out ⦄ := by
  unfold sample_sd_tail
  split
  next h => simp [sdTailPost,sdAdmitted]; scalar_tac
  next h =>
    have hn : 2 ≤ n.val := by scalar_tac
    have hl := limit_val
    apply WP.spec_bind (Usize.sub_spec (x := LIMIT) (y := 3#usize) (by scalar_tac))
    intro a ha
    apply WP.spec_bind (Usize.div_spec a (y := 5#usize) (by scalar_tac))
    intro b hb
    have hb' : b.val = 209714 := by scalar_tac
    split
    next h => simp [sdTailPost,sdAdmitted]; scalar_tac
    next h =>
      have hcap : 5*n.val+3 ≤ 1048576 := by scalar_tac
      have hadm : sdAdmitted n.val := ⟨hn,hcap⟩
      apply WP.spec_bind (Usize.mul_spec (x := 2#usize) (y := n) (by scalar_tac))
      intro a' ha'
      apply WP.spec_bind (Usize.add_spec (x := a') (y := 1#usize) (by scalar_tac))
      intro mean hm
      have hm' : mean.val = sdBase n.val-1 := by unfold sdBase; scalar_tac
      apply WP.spec_bind (Usize.sub_spec (x := mean) (y := 1#usize) (by scalar_tac))
      intro sum hs
      have hs' : sum.val = 2*n.val := by unfold sdBase at hm'; scalar_tac
      apply WP.spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new SdOp) (.Div sum n) (by change 0 < Usize.max; scalar_tac))
      intro code hc
      have hc' : code.val.map decodeSd = sdPrefix n.val 0 := by rw [hc]; simp [sdPrefix,sdSquares,decodeSd,hs']
      apply WP.spec_bind (sd_loop_spec n mean code hadm hm' hc')
      intro code1 h1
      have hlen : code1.val.length = 1+(3*n.val-1) := by
        have hh := congrArg List.length h1
        simp [sdPrefix,sd_squares_length] at hh
        omega
      apply WP.spec_bind (Usize.mul_spec (x := 5#usize) (y := n) (by scalar_tac))
      intro ss hss
      apply WP.spec_bind (Usize.add_spec (x := n) (y := 1#usize) (by scalar_tac))
      intro df hdf
      apply WP.spec_bind (alloc.vec.Vec.push_spec code1 (.Div ss df) (by scalar_tac))
      intro code2 h2
      apply WP.spec_bind (Usize.add_spec (x := ss) (y := 1#usize) (by scalar_tac))
      intro var hv
      apply WP.spec_bind (alloc.vec.Vec.push_spec code2 (.Sqrt var) (by rw [h2,List.length_append,List.length_singleton]; scalar_tac))
      intro code3 h3
      apply WP.spec_bind (Usize.add_spec (x := ss) (y := 2#usize) (by scalar_tac))
      intro result hr
      have hss' : ss.val = ssAt n.val (n.val-1) := by unfold ssAt sdBase; scalar_tac
      have hdf' : df.val = n.val+1 := by scalar_tac
      have hv' : var.val = varianceAt n.val := by unfold varianceAt sdBase; scalar_tac
      have hr' : result.val = sdAt n.val := by unfold sdAt varianceAt sdBase; scalar_tac
      apply (WP.spec_ok _).mpr
      refine ⟨hadm,?_,hr'⟩
      rw [h3,h2,List.map_append,List.map_append,h1]
      simp [sdTailRef,decodeSd,hss',hdf',hv',List.append_assoc]

end AxiomAD.L4Campaign.StructuredWorkspace

namespace AxiomAD.L4Campaign.StructuredWorkspace
open AxiomAD.L4Campaign.ExpansionLoops
set_option autoImplicit false

private theorem boundary_mono (sizes : List Nat) (base j k : Nat) (h : j ≤ k) :
    boundary sizes base j ≤ boundary sizes base k := by
  have hh := boundary_le_total (sizes.take k) base j
  simpa [boundary,List.take_take,Nat.min_eq_left h] using hh

-- The exact offsets also entail the arena safety properties. Empty regions
-- are represented by equal adjacent boundaries, not overlapping cells.
theorem arena_regions_spec (sizes : Slice Usize) (base limit : Usize) :
    arena_boundaries sizes base limit ⦃ out =>
      arenaPost (sizes.val.map (fun x : Usize => x.val)) base.val limit.val out ∧
      match out with
      | none => True
      | some ends =>
        (∀ j a, j ≤ sizes.length → (ends.val[j]?).map (fun x : Usize => x.val) = some a → base.val ≤ a ∧ a ≤ limit.val) ∧
        (∀ j size a b, j < sizes.length → (sizes.val[j]?).map (fun x : Usize => x.val) = some size →
          (ends.val[j]?).map (fun x : Usize => x.val) = some a →
          (ends.val[j+1]?).map (fun x : Usize => x.val) = some b → b = a+size) ∧
        (∀ j k a b, j < k → k < sizes.length →
          (ends.val[j+1]?).map (fun x : Usize => x.val) = some a →
          (ends.val[k]?).map (fun x : Usize => x.val) = some b → a ≤ b) ⦄ := by
  apply WP.spec_mono (arena_boundaries_spec sizes base limit)
  intro out ho
  refine ⟨ho,?_⟩
  cases out with
  | none => trivial
  | some ends =>
    let ns := sizes.val.map (fun x : Usize => x.val)
    have hlen : ns.length = sizes.length := by simp [ns,Slice.length]
    obtain ⟨ha,_,hp⟩ := ho
    change arenaAdmitted ns base.val limit.val at ha
    change ∀ j, j ≤ ns.length → (ends.val[j]?).map (fun x : Usize => x.val) = some (boundary ns base.val j) at hp
    refine ⟨?_,?_,?_⟩
    · intro j a hj hget
      have he := hp j (by omega)
      rw [hget] at he
      have h := Option.some.inj he
      have htop := boundary_le_total ns base.val j
      have ht := ha.2.2.2
      have hb : base.val ≤ boundary ns base.val j := by unfold boundary; omega
      omega
    · intro j size a b hj hs hget hget'
      have h1 := hp j (by omega)
      have h2 := hp (j+1) (by omega)
      rw [hget] at h1
      rw [hget'] at h2
      have h1' := Option.some.inj h1
      have h2' := Option.some.inj h2
      have hs' : ns[j]? = some size := by simpa [ns,List.getElem?_map] using hs
      have hstep := boundary_step ns base.val j size hs'
      omega
    · intro j k a b hj hk hget hget'
      have h1 := hp (j+1) (by omega)
      have h2 := hp k (by omega)
      rw [hget] at h1
      rw [hget'] at h2
      have h1' := Option.some.inj h1
      have h2' := Option.some.inj h2
      have hm := boundary_mono ns base.val (j+1) k (by omega)
      omega

private theorem sd_tail_reference_contract (n : Nat) (hn : 2 ≤ n) :
    (sdTailRef n).length = 3*n+2 ∧ chronological (2*n+1) (sdTailRef n) := by
  have hacc : prefixAcc (n+2) (n-1) = 2*n := by
    unfold prefixAcc
    split <;> omega
  have he : sampleSdCode n = prefixCode (n+2) false (n-1) ++ sdTailRef n := by
    simp [sampleSdCode,sdTailRef,sdPrefix,hacc,List.append_assoc]
  have h := sd_code_contract n hn
  rw [he,chronological_append,List.length_append,prefix_code_length] at h
  refine ⟨by omega,?_⟩
  rw [show 2*n+1 = n+2+(n-1) by omega]
  exact h.2.2

theorem sample_sd_tail_schedule_spec (n : Usize) :
    sample_sd_tail n ⦃ out => sdTailPost n.val out ∧
      match out with
      | none => True
      | some (code,index) => code.length = 3*n.val+2 ∧
          chronological (2*n.val+1) (code.val.map decodeSd) ∧ index.val+1 = 5*n.val+3 ⦄ := by
  apply WP.spec_mono (sample_sd_tail_spec n)
  intro out ho
  refine ⟨ho,?_⟩
  cases out with
  | none => trivial
  | some r =>
    obtain ⟨code,index⟩ := r
    obtain ⟨ha,hc,hi⟩ := ho
    have href := sd_tail_reference_contract n.val ha.1
    have hlen := congrArg List.length hc
    simp only [List.length_map] at hlen
    refine ⟨by change code.val.length = _; omega,?_,?_⟩
    · rw [hc]; exact href.2
    · unfold sdAt varianceAt sdBase at hi
      omega

end AxiomAD.L4Campaign.StructuredWorkspace
