import Binary64Certificate
import ElementaryRangeCertificates
import StableReductionCertificates
import Mathlib.Tactic.Linarith

namespace AxiomADResearch.NativeRangeAdmission
open BinaryRangeReduction Binary64Certificate StableRangeCertificates ElementaryRangeCertificates StableReductionCertificates

/-- Lower bound on |x| throughout the enclosure, even when it crosses zero. -/
def magnitudeFloor (b : Bounds) : ℚ := max 0 (max b.lo (-b.hi))

theorem magnitude_floor_sound (b : Bounds) (x : ℝ) (h : b.encloses x) :
    (magnitudeFloor b : ℝ) ≤ |x| := by
  unfold magnitudeFloor
  push_cast
  exact max_le (abs_nonneg _) (max_le (h.1.trans (le_abs_self x)) ((neg_le_neg h.2).trans (neg_le_abs x)))

/-- The relative budget uses a lower bound on the magnitude of the exact
    result, not the magnitude of a possibly erroneous reported value. -/
def acceptMixed (b : Bounds) (reported atol rtol : ℚ) : Bool :=
  decide (0 ≤ atol ∧ 0 ≤ rtol) && b.accept reported (atol+rtol*magnitudeFloor b)

theorem mixed_sound (b : Bounds) (reported atol rtol : ℚ) (x : ℝ) (he : b.encloses x)
    (h : acceptMixed b reported atol rtol = true) :
    |(reported : ℝ)-x| ≤ (atol : ℝ)+(rtol : ℝ)*|x| := by
  have hq : (0 ≤ atol ∧ 0 ≤ rtol) ∧ b.accept reported (atol+rtol*magnitudeFloor b) = true := by
    simpa [acceptMixed] using h
  have hr : 0 ≤ (rtol : ℝ) := by exact_mod_cast hq.1.2
  have hh := Bounds.accept_sound b x reported _ he hq.2
  push_cast at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (magnitude_floor_sound b x he) hr))

/-- Decode actual input/output bits; reject NaN, infinity, domain errors,
    rejected reductions and any result outside the certified error budget. -/
def checkUnary (enclose : ℚ → Nat → Option Bounds) (input output : Fields) (n : Nat)
    (atol rtol : ℚ) : Bool :=
  match decode input,decode output with
  | some x,some y =>
    match enclose x n with
    | some b => acceptMixed b y atol rtol
    | none => false
  | _,_ => false

theorem unary_sound (enclose : ℚ → Nat → Option Bounds) (f : ℝ → ℝ)
    (hs : ∀ x n b, enclose x n = some b → b.encloses (f (x : ℝ)))
    (input output : Fields) (n : Nat) (atol rtol : ℚ)
    (h : checkUnary enclose input output n atol rtol = true) :
    ∃ x y : ℚ, decode input = some x ∧ decode output = some y ∧
      |(y : ℝ)-f (x : ℝ)| ≤ (atol : ℝ)+(rtol : ℝ)*|f (x : ℝ)| := by
  unfold checkUnary at h
  cases hi : decode input <;> cases ho : decode output <;> simp only [hi,ho] at h
  all_goals try contradiction
  rename_i x y
  cases he : enclose x n with
  | none => simp [he] at h
  | some b =>
    exact ⟨x,y,rfl,rfl,mixed_sound _ _ _ _ _ (hs x n b he) (by simpa [he] using h)⟩

theorem exp_bits_sound (input output : Fields) (n : Nat) (atol rtol : ℚ)
    (h : checkUnary expFull input output n atol rtol = true) :
    ∃ x y : ℚ, decode input = some x ∧ decode output = some y ∧
      |(y : ℝ)-Real.exp (x : ℝ)| ≤ (atol : ℝ)+(rtol : ℝ)*|Real.exp (x : ℝ)| :=
  unary_sound expFull Real.exp exp_full_sound input output n atol rtol h

theorem log_bits_sound (input output : Fields) (n : Nat) (atol rtol : ℚ)
    (h : checkUnary logAuto input output n atol rtol = true) :
    ∃ x y : ℚ, decode input = some x ∧ decode output = some y ∧
      |(y : ℝ)-Real.log (x : ℝ)| ≤ (atol : ℝ)+(rtol : ℝ)*|Real.log (x : ℝ)| :=
  unary_sound logAuto Real.log (fun x n b h => (log_auto_sound x n b h).2) input output n atol rtol h

end AxiomADResearch.NativeRangeAdmission

open AxiomADResearch.BinaryRangeReduction AxiomADResearch.Binary64Certificate
  AxiomADResearch.StableRangeCertificates AxiomADResearch.ElementaryRangeCertificates
  AxiomADResearch.StableReductionCertificates AxiomADResearch.NativeRangeAdmission in
#eval show IO Unit from do
  let fields := fun (w : Nat) => fromBits ⟨w % 18446744073709551616,Nat.mod_lt _ (by decide)⟩
  -- Reports below are binary64 values computed by Python's math library.
  -- They are independent conformance fixtures, not premises of the theorems.
  let fixtures : List (String × (ℚ → Nat → Option Bounds) × Nat × Nat) := [
    ("expFull(0)",expFull,0,4607182418800017408),
    ("expFull(1e-100)",expFull,3110860544497550640,4607182418800017408),
    ("expFull(1)",expFull,4607182418800017408,4613303445314885481),
    ("expFull(-1)",expFull,13830554455654793216,4600298746774613816),
    ("expFull(700)",expFull,4649368480934526976,9155136748776909966),
    ("expFull(709.78)",expFull,4649454506724284170,9218844034771735220),
    ("expFull(-700)",expFull,13872740517789302784,58915316498509951),
    ("expFull(-744)",expFull,13873127545882279936,2),
    ("expFull(-745.2)",expFull,13873138101193906586,0),
    ("expFull(-746)",expFull,13873145138068324352,0),
    ("expFull(-1.79769313e+308)",expFull,18442240474082181119,0),
    ("logAuto(1)",logAuto,4607182418800017408,0),
    ("logAuto(0.5)",logAuto,4602678819172646912,13827790571168217583),
    ("logAuto(2)",logAuto,4611686018427387904,4604418534313441775),
    ("logAuto(1)",logAuto,4607182418800017407,13591863675404156928),
    ("logAuto(1)",logAuto,4607182418800017409,4372995238176751615),
    ("logAuto(4.94065646e-324)",logAuto,1,13873131416795836867),
    ("logAuto(2.22507386e-308)",logAuto,4503599627370496,13872814373467765970),
    ("logAuto(1.79769313e+308)",logAuto,9218868437227405311,4649454530587146735),
    ("logAuto(1e-300)",logAuto,118622047889322841,13872659378474614709),
    ("logAuto(1e+300)",logAuto,9094988921128908188,4649287341619838901),
    ("expm1Full(1e-100)",expm1Full,3110860544497550640,3110860544497550640),
    ("expm1Full(-1e-100)",expm1Full,12334232581352326448,12334232581352326448),
    ("expm1Full(0.5)",expm1Full,4602678819172646912,4604018381291261240),
    ("expm1Full(-1000)",expm1Full,13875379345695965184,13830554455654793216),
    ("expm1Full(700)",expm1Full,4649368480934526976,9155136748776909966),
    ("log1pFull(1e-100)",log1pFull,3110860544497550640,3110860544497550640),
    ("log1pFull(-1e-100)",log1pFull,12334232581352326448,12334232581352326448),
    ("log1pFull(-1)",log1pFull,13830554455654793215,13853739099206662138),
    ("log1pFull(1e+300)",log1pFull,9094988921128908188,4649287341619838901),
    ("softplusFull(0)",softplusFull,0,4604418534313441775),
    ("softplusFull(30)",softplusFull,4629137466983448576,4629137466983448602),
    ("softplusFull(-30)",softplusFull,13852509503838224384,4411934308301569562),
    ("softplusFull(1000)",softplusFull,4652007308841189376,4652007308841189376),
    ("softplusFull(-1000)",softplusFull,13875379345695965184,0),
    ("sigmoidFull(0)",sigmoidFull,0,4602678819172646912),
    ("sigmoidFull(30)",sigmoidFull,4629137466983448576,4607182418800016566),
    ("sigmoidFull(-30)",sigmoidFull,13852509503838224384,4411934308301569216),
    ("sigmoidFull(1000)",sigmoidFull,4652007308841189376,4607182418800017408),
    ("sigmoidFull(-1000)",sigmoidFull,13875379345695965184,0),
    ("curvatureFull(0)",curvatureFull,0,4598175219545276416),
    ("curvatureFull(30)",curvatureFull,4629137466983448576,4411934308301568523),
    ("curvatureFull(-30)",curvatureFull,13852509503838224384,4411934308301568523),
    ("logSigmoidFull(-30)",logSigmoidFull,13852509503838224384,13852509503838224410),
    ("logSigmoidFull(30)",logSigmoidFull,4629137466983448576,13635306345156345370),
    ("logSigmoidFull(-1000)",logSigmoidFull,13875379345695965184,13875379345695965184),
    ("logSigmoidFull(1000)",logSigmoidFull,4652007308841189376,9223372036854775808),
    ("log1mSigmoidFull(-30)",log1mSigmoidFull,13852509503838224384,13635306345156345370),
    ("log1mSigmoidFull(30)",log1mSigmoidFull,4629137466983448576,13852509503838224410),
    ("log1mExpFull(-1e-100)",log1mExpFull,12334232581352326448,13865677554486826226),
    ("log1mExpFull(-0.5)",log1mExpFull,13826050856027422720,13829948740686347878),
    ("log1mExpFull(-10)",log1mExpFull,13845191154443747328,13765196860790105633),
    ("log1mExpFull(-1000)",log1mExpFull,13875379345695965184,9223372036854775808),
    ("logitFull(0.5)",logitFull,4602678819172646912,0),
    ("logitFull(0.25)",logitFull,4598175219545276416,13830998565921293066),
    ("logitFull(1)",logitFull,4607182418800017407,4630367062351886330)
  ]
  let atol : ℚ := 1/2^1074
  let rtol : ℚ := 1/2^49
  for (label,f,x,y) in fixtures do
    unless checkUnary f (fields x) (fields y) 24 atol rtol do
      throw (IO.userError ("range certificate fixture failed: " ++ label))
  unless !(checkUnary expFull (fields 0) (fields 0) 24 atol rtol) &&
      !(checkUnary logAuto (fields 0) (fields 0) 24 atol rtol) &&
      !(checkUnary expFull (fields 9218868437227405312) (fields 0) 24 atol rtol) &&
      !(checkUnary expFull (fields 4649450441862545408) (fields 9218868437227405312) 24 atol rtol) &&
      (expFull 710 24).isNone && (logsumexpFull [] 24).isNone &&
      (log1mExpFull 0 24).isNone &&
      sqrtAccept 2 (14142135623730950/10^16) (14142135623730951/10^16)
        (14142135623730950/10^16) (1/10^15) &&
      !(sqrtAccept (-1) 0 1 0 1) do
    throw (IO.userError "range rejection or sqrt fixture")
  let xs : List ℚ := [1000,1000,0,-10000000000]
  match logsumexpFull xs 24, softmaxFull xs 1000 24, powFull 2 (-3) 24 with
  | some l,some p,some q =>
    unless l.accept (10006931471805599/10^13) (1/10^10) &&
        p.accept (1/2) (1/10^14) && q.accept (1/8) (1/10^14) do
      throw (IO.userError "shifted reduction or power fixture")
  | _,_,_ => throw (IO.userError "shifted reduction or power rejected")
  IO.println s!"PASS {fixtures.length} binary64 fixtures and invalid/shifted reduction/power/sqrt fixtures"
