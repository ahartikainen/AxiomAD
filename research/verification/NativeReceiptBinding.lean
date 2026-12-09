import NativeCertifiedGate

/-! Refinement of the actual Rust receipt guard, freshly extracted from
native_guards.rs. Bind all request words and the exact returned native words;
no assumption of numerical correctness of the native evaluator is required. -/
namespace AxiomADResearch.NativeReceiptBinding
open Aeneas Aeneas.Std Result ControlFlow native_guards NativeArithmeticTrace
  NativeTraceBinding NativeCertifiedRequest NativeCertifiedGate NativeOutputBudget NativeScalarGraphCompiler

def suffixMatches (packet observed : Words) : Prop :=
  observed.length ≤ packet.length ∧ ∀ i < observed.length,
    packet.val[packet.length-observed.length+i]! = observed.val[i]!

def receiptMatches (packet echo observed : Words) (count : Usize) : Prop :=
  echo.val = packet.val ∧ observed.length = count.val ∧ 0 < observed.length ∧ suffixMatches packet observed

private theorem suffix_loop_spec (packet observed : Words) (start i : Usize)
    (hs : start.val + observed.length = packet.length) (hi : i.val ≤ observed.length)
    (hp : ∀ j < i.val, packet.val[start.val+j]! = observed.val[j]!) :
    certificate_receipt_matches_loop packet observed start i ⦃ r => r = true → suffixMatches packet observed ⦄ := by
  unfold certificate_receipt_matches_loop
  apply loop.spec_decr_nat (fun j : Usize => observed.length-j.val)
    (fun j => j.val ≤ observed.length ∧ ∀ k < j.val, packet.val[start.val+k]! = observed.val[k]!) _ _ _ ?_ ⟨hi,hp⟩
  intro j hj
  obtain ⟨hj,hp⟩ := hj
  unfold certificate_receipt_matches_loop.body
  dsimp only
  split
  next h =>
    have hl : j.val < observed.length := h
    apply WP.spec_bind (Usize.add_spec (x:=start) (y:=j) (by have := packet.property; scalar_tac))
    intro index hindex
    have hv : index.val = start.val+j.val := by simpa using hindex
    have hbound : index.val < packet.length := by omega
    apply WP.spec_bind (Slice.index_usize_spec packet index hbound)
    intro a ha
    apply WP.spec_bind (Slice.index_usize_spec observed j hl)
    intro b hb
    split
    next _ => simp
    next he =>
      have hab : a = b := U64.bv_eq_imp_eq a b (BitVec.eq_of_toNat_eq (by simpa using he))
      have hw : a = packet.val[start.val+j.val]! := by rw [←hv,ha,getElem!_pos packet.val index.val hbound]
      have hx : b = observed.val[j.val]! := by rw [hb,getElem!_pos observed.val j.val hl]
      apply WP.spec_bind (Usize.add_spec (x:=j) (y:=1#usize) (by have := observed.property; scalar_tac))
      intro next hn
      have hn' : next.val = j.val+1 := by simpa using hn
      simp only [WP.spec_ok]
      refine ⟨⟨by omega,?_⟩,by omega⟩
      intro k hk
      by_cases h : k = j.val
      · rw [h,←hw,←hx,hab]
      · exact hp k (by omega)
  next h =>
    have h' : ¬ j.val < observed.length := h
    simp only [WP.spec_ok]
    intro _
    refine ⟨by omega,?_⟩
    intro k hk
    rw [show packet.length-observed.length=start.val by omega]
    exact hp k (by omega)

theorem certificate_receipt_matches_spec (packet echo observed : Words) (count : Usize) :
    certificate_receipt_matches packet echo observed count ⦃ r => r = true → receiptMatches packet echo observed count ⦄ := by
  unfold certificate_receipt_matches
  dsimp only
  split
  next _ => simp
  next h =>
    have hlen : packet.length = echo.length := by simpa using h
    split
    next _ => simp
    next h =>
      have hcount : observed.length = count.val := by simpa using h
      apply WP.spec_bind (core.slice.Slice.is_empty_spec observed)
      intro b hb
      split
      next _ => simp
      next he =>
        have hpos : 0 < observed.length := by simp_all; omega
        split
        next _ => simp
        next h =>
          have hl : observed.length < packet.length := by simpa using h
          apply WP.spec_bind (trace_prefix_matches_spec echo packet)
          intro b' hb'
          split
          next ht =>
            obtain ⟨_,heq⟩ := hb' ht
            have heq' : echo.val = packet.val := by
              apply List.ext_getElem (by exact hlen.symm)
              intro i hi hj
              simpa [getElem!_pos echo.val i hi,getElem!_pos packet.val i hj] using heq i hj
            apply WP.spec_bind (Usize.sub_spec (x:=Slice.len packet) (y:=Slice.len observed) (by simpa using hl.le))
            intro start hstart
            have hs : start.val = packet.length-observed.length := by simpa using hstart.1
            apply WP.spec_mono (suffix_loop_spec packet observed start 0#usize (by omega) (by simp) (by intro i hi; simp at hi))
            intro r hr hr'
            exact ⟨heq',hcount,hpos,hr hr'⟩
          next _ => simp

/-- The suffix check is extensional: it is not merely an agreement of hashes
or a check of the number of returned coordinates. -/
theorem suffix_matches_list (packet observed : Words) (h : suffixMatches packet observed) :
    packet.val.drop (packet.length-observed.length) = observed.val := by
  obtain ⟨hl,he⟩ := h
  change observed.val.length ≤ packet.val.length at hl
  change ∀ i < observed.val.length, packet.val[packet.val.length-observed.val.length+i]! = observed.val[i]! at he
  change packet.val.drop (packet.val.length-observed.val.length) = observed.val
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    have hidx : packet.val.length-observed.val.length+i < packet.val.length := by omega
    simp only [List.getElem_drop]
    rw [← getElem!_pos packet.val _ hidx,← getElem!_pos observed.val i hj]
    exact he i hj

/-- The canonical packet always ends in the actual observed words. -/
theorem encoded_observed_suffix (packet : Packet) :
    (encode packet).drop ((encode packet).length-packet.observed.length) = packet.observed.map (·.val) := by
  unfold encode
  simp only [List.length_append,List.length_map,Nat.add_sub_cancel]
  simpa only [List.length_append] using (List.drop_left (l₁ := [1,packet.request.inputs.length,packet.request.literals.length,packet.request.ops.length,packet.request.output,if packet.request.reuse then 1 else 0,packet.request.toleranceNum,packet.request.toleranceDen] ++ packet.request.groups.flatMap GroupSpec.code ++ packet.request.ops.flatten ++ [packet.observed.length]) (l₂ := packet.observed.map (·.val)))

/-- The actual extracted Rust guard composes with the executable Lean gate.
The receipt must originate from that gate, and its decimal fields must be
transported without substitution. These are explicit boundary premises,
not assumptions of numerical correctness of the native AD program. -/
theorem native_release_spec (raw echo observed : Words) (count : Usize)
    (producer : Producer) (receipt : Receipt)
    (hcert : certifyPacket (echo.val.map (·.val)) producer = some receipt)
    (hcount : count.val = receipt.radii.length) :
    certificate_receipt_matches raw echo observed count ⦃ r => r = true →
      ∃ (packet : Packet) (p : Prepared packet.request.flat.length),
        decode (raw.val.map (·.val)) = some packet ∧ Bound packet.request p ∧
        observed.val = packet.observed ∧ BatchPost p.model (prefixEnv p.inputs packet.request.flat.length)
          (prefixEnv p.directions packet.request.flat.length) packet.request.tolerance
          p.coordinates observed.val receipt.radii ⦄ := by
  apply WP.spec_mono (certificate_receipt_matches_spec raw echo observed count)
  intro b hguard htrue
  obtain ⟨hraw,hobs,_,hsuf⟩ := hguard htrue
  rw [hraw] at hcert
  obtain ⟨_,packet,p,hdecode,_,hb,_,hlen,hs⟩ := certifyPacket_sound _ _ _ hcert
  have hlen' : observed.val.length = packet.observed.length := by
    change observed.val.length = count.val at hobs
    omega
  have henc := decode_exact _ _ hdecode
  have hdrop := suffix_matches_list raw observed hsuf
  have hmap := congrArg (List.map (fun x : U64 => x.val)) hdrop
  rw [List.map_drop] at hmap
  change (raw.val.map (fun x : U64 => x.val)).drop (raw.val.length-observed.val.length) = observed.val.map (fun x : U64 => x.val) at hmap
  have hrawlen := congrArg List.length henc
  simp only [List.length_map] at hrawlen
  rw [← henc,← hrawlen,hlen',encoded_observed_suffix] at hmap
  have he : observed.val = packet.observed := (show Function.Injective (fun x : U64 => x.val) from fun _ _ h => UScalar.eq_of_val_eq h).list_map hmap.symm
  exact ⟨packet,p,hdecode,hb,he,he ▸ hs⟩

/-- The oracle is explicitly a trusted receipt transport, not a trusted AD
algorithm. Its success must correspond to the executable Lean certificate
and its R values must decode to the very same rational radius list. -/
def authentic (decodeRadius : R → ℚ) (receipt : CertificateReceipt R) : Prop :=
  ∃ (producer : Producer) (r : Receipt),
    certifyPacket (receipt.echo.val.map (·.val)) producer = some r ∧
      receipt.radii.val.map decodeRadius = r.radii

theorem release_certified_words_spec (inst : ReceiptProvider P R) (provider : P)
    (packet : Words) (observed : alloc.vec.Vec U64) (decodeRadius : R → ℚ)
    (horacle : inst.certificate provider packet ⦃ r => ∀ c, r = some c → authentic decodeRadius c ⦄) :
    release_certified_words inst provider packet observed ⦃ r => ∀ result, r = some result →
      result.observed = observed ∧
      ∃ (request : Packet) (p : Prepared request.request.flat.length),
        decode (packet.val.map (·.val)) = some request ∧ Bound request.request p ∧
        result.observed.val = request.observed ∧ BatchPost p.model (prefixEnv p.inputs request.request.flat.length)
          (prefixEnv p.directions request.request.flat.length) request.request.tolerance
          p.coordinates result.observed.val (result.radii.val.map decodeRadius) ⦄ := by
  unfold release_certified_words
  apply WP.spec_bind horacle
  intro r hr
  cases r with
  | none => simp
  | some c =>
    obtain ⟨producer,receipt,hcert,hradii⟩ := hr c rfl
    dsimp only
    have hcount : (alloc.vec.Vec.len c.radii).val = receipt.radii.length := by
      have he := congrArg List.length hradii
      simpa using he
    have hg := native_release_spec packet (alloc.vec.Vec.deref c.echo) (alloc.vec.Vec.deref observed) (alloc.vec.Vec.len c.radii) producer receipt (by simpa only [alloc.vec.Vec.deref,alloc.vec.Vec.val,Slice.from_val] using hcert) hcount
    apply WP.spec_bind hg
    intro b hb
    split
    next ht =>
      simp only [WP.spec_ok]
      intro result he
      cases he
      obtain ⟨req,p,hreq,hbind,hobs,hs⟩ := hb ht
      refine ⟨rfl,req,p,hreq,hbind,?_,?_⟩
      · simpa only [alloc.vec.Vec.deref,alloc.vec.Vec.val,Slice.from_val] using hobs
      · rw [hradii]
        simpa only [alloc.vec.Vec.deref,alloc.vec.Vec.val,Slice.from_val] using hs
    next _ => simp

theorem release_certified_words_rejected (inst : ReceiptProvider P R) (provider : P)
    (packet : Words) (observed : alloc.vec.Vec U64)
    (h : inst.certificate provider packet = .ok none) :
    release_certified_words inst provider packet observed = .ok none := by
  simp [release_certified_words,h]

end AxiomADResearch.NativeReceiptBinding
