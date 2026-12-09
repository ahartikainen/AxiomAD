import NativeProductionPacketProof
import NativeTextCodecProof
import NativeCertifiedGate

/-! Compose the actual production request and receipt functions. These
    statements do not model Rust String construction or process transport. -/
namespace AxiomADResearch.NativeProductionTextGateProof
open Aeneas Aeneas.Std NativeCertifiedRequest NativeCertifiedGate NativeCertifiedText
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem packet_text_roundtrip (p : Packet)
    (hg : ∀ g ∈ p.request.groups, g.valid = true ∧ g.words.length ≤ 24)
    (hn : p.request.inputs.length + p.request.literals.length ≤ 24)
    (ho : p.request.ops.length ≤ 12)
    (hr : ∀ row ∈ p.request.ops, row.length = 3)
    (ht : p.request.toleranceDen ≠ 0)
    (hw : p.observed.length ≤ 49)
    (ha : NativeWireRefinement.Admissible (encode p)) :
    (parseLine (encodeLine (encode p))).bind decode = some p := by
  rw [NativeTextCodecProof.request_text_complete _ ha]
  exact NativeProductionPacketProof.decode_encode_complete p hg hn ho hr ht hw

/-- The gate's actual receipt can be rendered by the actual production text
    encoder and read back as the same ordered exact rationals. Soundness of
    the gate is preserved without introducing a trust premise about formatting. -/
theorem certified_receipt_text_sound (xs : List Nat) (producer : Producer)
    (receipt : Receipt) (s : String)
    (hc : certifyPacket xs producer = some receipt)
    (he : encodeReceipt receipt.echo receipt.radii = some s) :
    ReceiptSound xs receipt ∧ ∃ ps,
      NativeTextCodecProof.parseReceiptLine xs s = some ps ∧
      ps.map (fun p => mkRat (Int.ofNat p.1) p.2) = receipt.radii := by
  have hs := certifyPacket_sound xs producer receipt hc
  refine ⟨hs,?_⟩
  rw [← hs.1]
  exact NativeTextCodecProof.encode_receipt_roundtrip _ _ _ he

end AxiomADResearch.NativeProductionTextGateProof
