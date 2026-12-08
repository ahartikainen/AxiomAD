import NativeBinary64Arithmetic
import NativeNegateWord

open Aeneas Aeneas.Std Result

namespace AxiomADResearch.NativeBinary64Dispatch
open native_guards NativeBinary64Cells NativeBinary64Arithmetic NativeNegateWord

def oneParts : BinaryParts := ⟨false,4503599627370496#u128,1022#u32⟩

theorem oneParts_valid : validParts oneParts := by unfold validParts oneParts mantissaMax fractionUnit; decide

inductive WordPairSpec (a b c out : Nat) (x y : BinaryParts) : Nat → Prop where
  | neg (h : out = flipped a) : WordPairSpec a b c out x y 0
  | square (h : productSpec x x y) : WordPairSpec a b c out x y 1
  | reciprocal (h : quotientSpec oneParts x y) : WordPairSpec a b c out x y 2
  | add (z : BinaryParts) (hz : partsPost b (some z))
      (h : signedCell (signedScaled x+signedScaled z) (x.negative && z.negative) y 2 0) : WordPairSpec a b c out x y 3
  | sub (z : BinaryParts) (hz : partsPost (flipped b) (some z))
      (h : signedCell (signedScaled x+signedScaled z) (x.negative && z.negative) y 2 0) : WordPairSpec a b c out x y 4
  | mul (z : BinaryParts) (hz : partsPost b (some z)) (h : productSpec x z y) : WordPairSpec a b c out x y 5
  | div (z : BinaryParts) (hz : partsPost b (some z)) (h : quotientSpec x z y) : WordPairSpec a b c out x y 6
  | root (h : squareRootSpec x y) : WordPairSpec a b c out x y 7
  | fma (z v : BinaryParts) (hz : partsPost b (some z)) (hv : partsPost c (some v))
      (h : signedCell (signedScaled x*signedScaled z+signedScaled v*(2^1074 : Int))
        ((x.negative != z.negative) && v.negative) y 0 1072) : WordPairSpec a b c out x y 8

def wordCertificate (op a b c out : Nat) : Prop :=
  ∃ x y, partsPost a (some x) ∧ partsPost out (some y) ∧ WordPairSpec a b c out x y op

/-- The actual public raw-word dispatcher cannot accept a result unless the
    appropriate exact integer rounding certificate holds for its decoded words. -/
theorem certify_scalar_word_spec (op : U8) (a b c out : U64) :
    certify_scalar_word op a b c out ⦃ r => r = true → wordCertificate op.val a.val b.val c.val out.val ⦄ := by
  unfold certify_scalar_word
  apply WP.spec_bind (binary_parts_spec a)
  intro o h
  cases o with
  | none => simp
  | some x =>
    dsimp only
    apply WP.spec_bind (binary_parts_spec out)
    intro u hu
    cases u with
    | none => simp
    | some y =>
      dsimp only
      have hx := partsPost_valid a.val x h
      have hy := partsPost_valid out.val y hu
      refine WP.spec_mono (P₀ := fun r => r = true → WordPairSpec a.val b.val c.val out.val x y op.val) ?_ ?_
      · split
        next he =>
          subst op
          apply WP.spec_bind (negate_word_spec a)
          intro w hw
          apply (WP.spec_ok _).mpr
          intro ht
          have he' : w = out := of_decide_eq_true ht
          apply WordPairSpec.neg
          rw [← he',hw]
        next _ =>
          split
          next he =>
            subst op
            apply WP.spec_mono (certify_product_spec x x y hx hx hy)
            intro r hr ht
            exact WordPairSpec.square (of_decide_eq_true (hr.symm.trans ht))
          next _ =>
            split
            next he =>
              subst op
              apply WP.spec_mono (certify_quotient_spec oneParts x y oneParts_valid hx hy)
              intro r hr ht
              exact WordPairSpec.reciprocal (of_decide_eq_true (hr.symm.trans ht))
            next _ =>
              split
              next he =>
                subst op
                apply WP.spec_mono (certify_root_spec x y hx)
                intro r hr ht
                exact WordPairSpec.root (of_decide_eq_true (hr.symm.trans ht))
              next _ =>
                have hbw : (if op = 4#u8 then negate_word b else ok b) ⦃ r =>
                    r.val = if op.val = 4 then flipped b.val else b.val ⦄ := by
                  split
                  next hh =>
                    have ht : op.val = 4 := by simpa using congrArg (fun x : U8 => x.val) hh
                    simpa [ht] using negate_word_spec b
                  next hh =>
                    have ht : op.val ≠ 4 := by intro he; apply hh; apply UScalar.eq_of_val_eq; simpa using he
                    simp [ht]
                apply WP.spec_bind hbw
                intro bw hbw'
                apply WP.spec_bind (binary_parts_spec bw)
                intro o hb
                cases o with
                | none => exact (WP.spec_ok _).mpr (by intro h; cases h)
                | some z =>
                  dsimp only
                  have hz := partsPost_valid bw.val z hb
                  rw [hbw'] at hb
                  split
                  next he =>
                    subst op
                    apply WP.spec_mono (certify_sum_spec x z y hx hz)
                    intro r hr ht
                    exact WordPairSpec.add z (by simpa only [show (3#u8).val = 3 by decide,show (3:Nat) ≠ 4 by decide,ite_false] using hb) (hr ht)
                  next _ =>
                    split
                    next he =>
                      subst op
                      apply WP.spec_mono (certify_sum_spec x z y hx hz)
                      intro r hr ht
                      exact WordPairSpec.sub z (by simpa only [show (4#u8).val = 4 by decide,ite_true] using hb) (hr ht)
                    next _ =>
                      split
                      next he =>
                        subst op
                        apply WP.spec_mono (certify_product_spec x z y hx hz hy)
                        intro r hr ht
                        exact WordPairSpec.mul z (by simpa only [show (5#u8).val = 5 by decide,show (5:Nat) ≠ 4 by decide,ite_false] using hb) (of_decide_eq_true (hr.symm.trans ht))
                      next _ =>
                        split
                        next he =>
                          subst op
                          apply WP.spec_mono (certify_quotient_spec x z y hx hz hy)
                          intro r hr ht
                          exact WordPairSpec.div z (by simpa only [show (6#u8).val = 6 by decide,show (6:Nat) ≠ 4 by decide,ite_false] using hb) (of_decide_eq_true (hr.symm.trans ht))
                        next _ =>
                          split
                          next he =>
                            subst op
                            apply WP.spec_bind (binary_parts_spec c)
                            intro o hc
                            cases o with
                            | none => exact (WP.spec_ok _).mpr (by intro h; cases h)
                            | some v =>
                              dsimp only
                              have hv := partsPost_valid c.val v hc
                              apply WP.spec_mono (certify_fused_spec x z v y hx hz hv hy)
                              intro r hr ht
                              exact WordPairSpec.fma z v (by simpa only [show (8#u8).val = 8 by decide,show (8:Nat) ≠ 4 by decide,ite_false] using hb) hc (hr ht)
                          next _ => exact (WP.spec_ok _).mpr (by intro h; cases h)
      · intro r hr ht
        exact ⟨x,y,h,hu,hr ht⟩

end AxiomADResearch.NativeBinary64Dispatch
