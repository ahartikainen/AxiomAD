import StructuredSelectionProof
import StructuredMatrixGridProof

namespace AxiomAD.L4Campaign.MatrixBlockComposition
open Aeneas Aeneas.Std Result structured_selection
open AxiomAD.L4Campaign.StructuredSelection
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Block := alloc.vec.Vec DotOp × Usize
abbrev RefBlock := List RefOp × Nat

def decodeBlock (b : Block) : RefBlock := (b.1.val.map decodeDot,b.2.val)

-- This is a Lean composition of the extracted dot emitter, not a claim
-- of correspondence for the Rust matrix adapter's chunking loop.
noncomputable def emitBlocks (base : Usize) : List (Slice Operand) → Result (Option (List Block))
  | [] => ok (some [])
  | xs::rest => do
      let o ← dot_block xs base
      match o with
      | none => ok none
      | some b => do
          let next ← b.2 + 1#usize
          let tail ← emitBlocks next rest
          ok (tail.map (fun ts => b::ts))

noncomputable def blocksRef (base : Nat) : List (Slice Operand) → Option (List RefBlock)
  | [] => some []
  | xs::rest => by
      classical
      exact if dotAdmitted xs.val base then
        (blocksRef (base+dotLen xs.length) rest).map
          (fun tail => (dotPrefix xs.val base xs.length,base+dotLen xs.length-1)::tail)
      else none

theorem emit_blocks_exact (base : Usize) (slices : List (Slice Operand)) :
    emitBlocks base slices ⦃ r => r.map (List.map decodeBlock) = blocksRef base.val slices ⦄ := by
  induction slices generalizing base with
  | nil => exact (WP.spec_ok _).mpr rfl
  | cons xs rest ih =>
    rw [emitBlocks,blocksRef]
    apply WP.spec_bind (dot_block_schedule_spec xs base)
    intro o ho
    cases o with
    | none =>
      have hn : ¬ dotAdmitted xs.val base.val := ho.1
      simp only [hn,ite_false]
      exact (WP.spec_ok _).mpr rfl
    | some b =>
      obtain ⟨code,index⟩ := b
      obtain ⟨⟨hadm,hcode,hout⟩,hlen,hchrono,hidx,hbound⟩ := ho
      simp only [hadm,ite_true]
      apply WP.spec_bind (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      intro next hnext
      have he : next.val = base.val+dotLen xs.length := by scalar_tac
      have hi : index.val = base.val+dotLen xs.length-1 := by scalar_tac
      apply WP.spec_bind (ih next)
      intro r hr
      apply (WP.spec_ok _).mpr
      rw [←he,←hr]
      cases r <;> simp [decodeBlock,hcode,hi,he]

-- An independent arithmetic identity connects the matrix-grid index to
-- its row-major cell and within-cell contraction index.
private theorem cell_contraction_index (rows cols inner cell k : Nat)
    (_hc : 0 < cols) (hi : 0 < inner) (hcell : cell < rows*cols) (hk : k < inner) :
    (cell*inner+k)/(cols*inner) = cell/cols ∧
    (cell*inner+k)/inner%cols = cell%cols ∧
    (cell*inner+k)%inner = k ∧ cell*inner+k < rows*cols*inner := by
  have hdiv : (cell*inner+k)/inner = cell := by
    rw [Nat.mul_comm cell inner,Nat.mul_add_div hi,Nat.div_eq_of_lt hk,Nat.add_zero]
  have hmod : (cell*inner+k)%inner = k := by
    rw [Nat.mul_comm cell inner,Nat.mul_add_mod,Nat.mod_eq_of_lt hk]
  have hrow : (cell*inner+k)/(cols*inner) = cell/cols := by
    rw [Nat.mul_comm cols inner,←Nat.div_div_eq_div_mul,hdiv]
  have hb : (cell+1)*inner ≤ rows*cols*inner := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul,Nat.one_mul] at hb
  exact ⟨hrow,by rw [hdiv],hmod,by omega⟩

end AxiomAD.L4Campaign.MatrixBlockComposition
