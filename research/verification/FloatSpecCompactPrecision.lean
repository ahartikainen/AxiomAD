import FloatSpecRangePrecision
import CertifiedJetArithmetic

namespace AxiomADResearch.FloatSpecCompactPrecision
open FloatSpecRoundingBudget FloatSpecRangePrecision CertifiedJetArithmetic
open FloatSpec.Core.Defs
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096

local notation "RN32" => roundNearest 24 128
local notation "RN64" => roundNearest 53 1024

/-- The unbounded FLT binary32 model fixes a bounded dyadic. As in
    dyadic_exact64, native finite-range admission is separate. -/
theorem dyadic_exact32 (m e : Int) (hm : |m| < 2^24) (he : -149 ≤ e) :
    RN32 ((m:ℝ)*(2:ℝ)^e) = (m:ℝ)*(2:ℝ)^e := by
  have hf : FloatSpec.Core.FLT.FLT_format 24 (-149) 2 ((m:ℝ)*(2:ℝ)^e) := by
    refine ⟨⟨m,e⟩,rfl,?_,he⟩
    simpa [FloatSpec.Core.Zaux.Zpower] using hm
  have hg := FloatSpec.Core.FLT.generic_format_FLT (prec:=24) (emin:=-149) 2 _ hf
  change FloatSpec.Core.Generic_fmt.generic_format 2 (FloatSpec.Core.FLT.FLT_exp 24 (-149)) _ at hg
  unfold roundNearest
  apply FloatSpec.Core.Generic_fmt.roundR_generic 2 _ _ _ (by norm_num)
  exact hg

theorem binary16_widen32 (m e : Int) (hm : |m| < 2^11) (he : -24 ≤ e) :
    RN32 ((m:ℝ)*(2:ℝ)^e) = (m:ℝ)*(2:ℝ)^e :=
  dyadic_exact32 m e (hm.trans (by norm_num)) (by grind)

theorem bfloat16_widen32 (m e : Int) (hm : |m| < 2^8) (he : -133 ≤ e) :
    RN32 ((m:ℝ)*(2:ℝ)^e) = (m:ℝ)*(2:ℝ)^e :=
  dyadic_exact32 m e (hm.trans (by norm_num)) (by grind)

theorem binary16_widen64 (m e : Int) (hm : |m| < 2^11) (he : -24 ≤ e) :
    RN64 ((m:ℝ)*(2:ℝ)^e) = (m:ℝ)*(2:ℝ)^e :=
  dyadic_exact64 m e (hm.trans (by norm_num)) (by grind)

theorem bfloat16_widen64 (m e : Int) (hm : |m| < 2^8) (he : -133 ≤ e) :
    RN64 ((m:ℝ)*(2:ℝ)^e) = (m:ℝ)*(2:ℝ)^e :=
  dyadic_exact64 m e (hm.trans (by norm_num)) (by grind)

/-- Evaluate one exact local product in binary32, then accumulate its
    rounded value in binary64. No global assumption about the magnitudes
    of other operations is needed. -/
noncomputable def wideStep (a : Ball s) (x : ℝ) : Ball (s+x) :=
  let b : Ball x := ⟨RN32 x,budget 24 128 x,round_error 24 128 (by norm_num) x⟩
  add a b ⟨RN64 (a.center+b.center),budget 53 1024 (a.center+b.center),
    round_error 53 1024 (by norm_num) _⟩

theorem wide_step_center (a : Ball s) (x : ℝ) :
    (wideStep a x).center = RN64 (a.center+RN32 x) := rfl

theorem wide_step_error (a : Ball s) (x : ℝ) :
    |RN64 (a.center+RN32 x)-(s+x)| ≤
      budget 53 1024 (a.center+RN32 x)+a.radius+budget 24 128 x :=
  (wideStep a x).sound

noncomputable def wideFold (s : ℝ) : List ℝ → ℝ
  | [] => s
  | x :: xs => wideFold (RN64 (s+RN32 x)) xs

noncomputable def exactFold (s : ℝ) : List ℝ → ℝ
  | [] => s
  | x :: xs => exactFold (s+x) xs

noncomputable def certifyWide (a : Ball s) (xs : List ℝ) : Ball (exactFold s xs) :=
  match xs with
  | [] => a
  | x :: rest => certifyWide (wideStep a x) rest

theorem wide_fold_center (a : Ball s) (xs : List ℝ) :
    (certifyWide a xs).center = wideFold a.center xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [certifyWide,wideFold,ih,wide_step_center]

theorem wide_fold_sound (a : Ball s) (xs : List ℝ) :
    |wideFold a.center xs-exactFold s xs| ≤ (certifyWide a xs).radius := by
  rw [← wide_fold_center]
  exact (certifyWide a xs).sound

/-- The packed binary32 kernel returns a binary32 score/value. Account for
    this final narrowing rather than silently treating it as binary64. -/
theorem narrow_after_wide (a : Ball s) (xs : List ℝ) :
    |RN32 (wideFold a.center xs)-exactFold s xs| ≤
      budget 24 128 (wideFold a.center xs)+(certifyWide a xs).radius :=
  (abs_sub_le _ _ _).trans (add_le_add (round_error 24 128 (by norm_num) _) (wide_fold_sound a xs))

end AxiomADResearch.FloatSpecCompactPrecision
