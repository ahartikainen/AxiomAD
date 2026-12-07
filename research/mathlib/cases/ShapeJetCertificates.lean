import ShapeNumericalCertificates
import IncompleteGammaShape
import IncompleteBetaShape

namespace AxiomADResearch.ShapeJetCertificates
open ShapeNumericalCertificates IncompleteGammaShape IncompleteBetaShape
open IncompleteGammaCertificates IncompleteBetaCertificates
open BinaryRangeReduction StableRangeCertificates ElementaryRangeCertificates SignedIntervalCertificates
open GammaDerivativeCertificates LogGammaCertificate Real Set Filter
open scoped Topology
set_option maxHeartbeats 4000000

def subBounds (a b : Bounds) : Bounds := add a (neg b)

theorem sub_bounds_sound (a b : Bounds) (x y : ℝ) (hx : a.encloses x) (hy : b.encloses y) :
    (subBounds a b).encloses (x-y) := by
  simpa only [subBounds,sub_eq_add_neg] using add_sound a (neg b) x (-y) hx (neg_sound b y hy)

def firstShape (m0 m1 s : Bounds) : Bounds := subBounds m1 (product s m0)

theorem first_shape_sound (m0 m1 s : Bounds) (x y z : ℝ) (h0 : m0.encloses x) (h1 : m1.encloses y) (hs : s.encloses z) :
    (firstShape m0 m1 s).encloses (y-z*x) :=
  sub_bounds_sound _ _ _ _ h1 (product_sound _ _ _ _ hs h0)

def secondShape (m0 m1 m2 s ds : Bounds) : Bounds :=
  add (subBounds m2 (scale (product s m1) 2)) (product (subBounds (product s s) ds) m0)

theorem second_shape_sound (m0 m1 m2 s ds : Bounds) (x y z u v : ℝ)
    (h0 : m0.encloses x) (h1 : m1.encloses y) (h2 : m2.encloses z) (hs : s.encloses u) (hd : ds.encloses v) :
    (secondShape m0 m1 m2 s ds).encloses (z-2*u*y+(u^2-v)*x) := by
  have h := add_sound _ _ _ _ (sub_bounds_sound _ _ _ _ h2 (scale_sound _ 2 _ (product_sound _ _ _ _ hs h1)))
    (product_sound _ _ _ _ (sub_bounds_sound _ _ _ _ (product_sound _ _ _ _ hs hs) hd) h0)
  push_cast at h
  simpa only [secondShape,pow_two,mul_assoc] using h

def crossShape (m0 ma mb mab sa sb ds : Bounds) : Bounds :=
  add (subBounds (subBounds mab (product sa mb)) (product sb ma)) (product (subBounds (product sa sb) ds) m0)

theorem cross_shape_sound (m0 ma mb mab sa sb ds : Bounds) (x y z w u v d : ℝ)
    (h0 : m0.encloses x) (ha : ma.encloses y) (hb : mb.encloses z) (hab : mab.encloses w)
    (hsa : sa.encloses u) (hsb : sb.encloses v) (hd : ds.encloses d) :
    (crossShape m0 ma mb mab sa sb ds).encloses (w-u*z-v*y+(u*v-d)*x) :=
  add_sound _ _ _ _ (sub_bounds_sound _ _ _ _ (sub_bounds_sound _ _ _ _ hab (product_sound _ _ _ _ hsa hb))
    (product_sound _ _ _ _ hsb ha)) (product_sound _ _ _ _ (sub_bounds_sound _ _ _ _ (product_sound _ _ _ _ hsa hsb) hd) h0)

structure GammaJet where
  value : Bounds
  da : Bounds
  dx : Bounds
  daa : Bounds
  dax : Bounds
  dxx : Bounds

def gammaJetFull (a x : ℚ) (depth n order : ℕ) : Option GammaJet :=
  if 0 < x then do
    let m0 ← gammaMomentFull a x 0 depth n order
    let m1 ← gammaMomentFull a x 1 depth n order
    let m2 ← gammaMomentFull a x 2 depth n order
    let s ← psiFull a n order
    let ds ← trigammaFull a n
    let p ← powFull x (a-1) order
    let e ← expFull (-x) order
    let g ← gammaFull a n order
    let f ← quotient (product p e) g
    let l ← logAuto x order
    pure ⟨m0, firstShape m0 m1 s, f, secondShape m0 m1 m2 s ds,
      product f (subBounds l s), scale f ((a-1)/x-1)⟩
  else none

theorem gamma_jet_full_sound (a x : ℚ) (depth n order : ℕ) (v : GammaJet)
    (h : gammaJetFull a x depth n order = some v) :
    0 < a ∧ 0 < x ∧ v.value.encloses (gammaP a x) ∧
    v.da.encloses (gammaShapeScore a x) ∧ v.dx.encloses (gammaPdf a x) ∧
    v.daa.encloses (gammaShapeHessian a x) ∧
    v.dax.encloses (gammaPdf a x*(Real.log x-psi a)) ∧
    v.dxx.encloses (gammaPdf a x*(((a:ℝ)-1)/(x:ℝ)-1)) := by
  unfold gammaJetFull at h
  split at h
  next hx =>
    rcases Option.bind_eq_some_iff.mp h with ⟨m0,h0,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨m1,h1,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨m2,h2,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨s,hs,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨ds,hds,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨p,hp,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨e,he,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨g,hg,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨f,hf,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨l,hl,h⟩
    simp only [Option.pure_def,Option.some.injEq] at h
    subst v
    obtain ⟨ha,_,_,hm0⟩ := gamma_moment_full_sound _ _ _ _ _ _ _ h0
    have hm1 := (gamma_moment_full_sound _ _ _ _ _ _ _ h1).2.2.2
    have hm2 := (gamma_moment_full_sound _ _ _ _ _ _ _ h2).2.2.2
    have hscore := (psi_full_sound _ _ _ _ hs).2
    have hcurv := (trigamma_full_sound _ _ _ hds).2
    have hp' := (pow_full_sound _ _ _ _ hp).2
    have he' := exp_full_sound _ _ _ he
    push_cast at hp' he'
    have hpdf : f.encloses (gammaPdf a x) :=
      (quotient_sound _ _ _ _ _ (product_sound _ _ _ _ hp' he') (gamma_full_sound _ _ _ _ hg).2 hf).2
    have hlast := scale_sound f ((a-1)/x-1) _ hpdf
    push_cast at hlast
    refine ⟨ha,hx,?_,first_shape_sound _ _ _ _ _ _ hm0 hm1 hscore,hpdf,
      second_shape_sound _ _ _ _ _ _ _ _ _ _ hm0 hm1 hm2 hscore hcurv,
      product_sound _ _ _ _ hpdf (sub_bounds_sound _ _ _ _ (log_auto_sound _ _ _ hl).2 hscore),?_⟩
    · simpa only [gamma_moment_zero] using hm0
    · simpa only [mul_comm] using hlast
  next _ => contradiction

structure BetaJet where
  value : Bounds
  da : Bounds
  db : Bounds
  dx : Bounds
  daa : Bounds
  dab : Bounds
  dbb : Bounds
  dax : Bounds
  dbx : Bounds
  dxx : Bounds

def betaJetFull (a b x : ℚ) (depth n order : ℕ) : Option BetaJet :=
  if 0 < x ∧ x < 1 then do
    let m0 ← betaMomentFull a b x 0 0 depth n order
    let ma ← betaMomentFull a b x 1 0 depth n order
    let mb ← betaMomentFull a b x 0 1 depth n order
    let maa ← betaMomentFull a b x 2 0 depth n order
    let mab ← betaMomentFull a b x 1 1 depth n order
    let mbb ← betaMomentFull a b x 0 2 depth n order
    let pa ← psiFull a n order
    let pb ← psiFull b n order
    let ps ← psiFull (a+b) n order
    let ta ← trigammaFull a n
    let tb ← trigammaFull b n
    let ts ← trigammaFull (a+b) n
    let p ← powFull x (a-1) order
    let q ← powFull (1-x) (b-1) order
    let z ← betaNormFull a b n order
    let f ← quotient (product p q) z
    let lx ← logAuto x order
    let ly ← logAuto (1-x) order
    let sa := subBounds pa ps
    let sb := subBounds pb ps
    pure ⟨m0,firstShape m0 ma sa,firstShape m0 mb sb,f,
      secondShape m0 ma maa sa (subBounds ta ts), crossShape m0 ma mb mab sa sb (neg ts),
      secondShape m0 mb mbb sb (subBounds tb ts), product f (subBounds lx sa),
      product f (subBounds ly sb), scale f ((a-1)/x-(b-1)/(1-x))⟩
  else none

theorem beta_jet_full_sound (a b x : ℚ) (depth n order : ℕ) (v : BetaJet)
    (h : betaJetFull a b x depth n order = some v) :
    0 < a ∧ 0 < b ∧ 0 < x ∧ x < 1 ∧ v.value.encloses (betaI a b x) ∧
    v.da.encloses (shapeA a b x) ∧ v.db.encloses (shapeB a b x) ∧ v.dx.encloses (betaPdf a b x) ∧
    v.daa.encloses (shapeAA a b x) ∧ v.dab.encloses (shapeAB a b x) ∧ v.dbb.encloses (shapeBB a b x) ∧
    v.dax.encloses (betaPdf a b x*(Real.log x-scoreA a b)) ∧
    v.dbx.encloses (betaPdf a b x*(Real.log (1-x)-scoreB a b)) ∧
    v.dxx.encloses (betaPdf a b x*(((a:ℝ)-1)/x-((b:ℝ)-1)/(1-x))) := by
  unfold betaJetFull at h
  split at h
  next hx =>
    rcases Option.bind_eq_some_iff.mp h with ⟨m0,h0,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨ma,hma,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨mb,hmb,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨maa,hmaa,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨mab,hmab,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨mbb,hmbb,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨pa,hpa,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨pb,hpb,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨ps,hps,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨ta,hta,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨tb,htb,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨ts,hts,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨p,hp,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨q,hq,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨z,hz,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨f,hf,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨lx,hlx,h⟩
    rcases Option.bind_eq_some_iff.mp h with ⟨ly,hly,h⟩
    simp only [Option.pure_def,Option.some.injEq] at h
    subst v
    obtain ⟨ha,hb,_,_,_,hm0⟩ := beta_moment_full_sound _ _ _ _ _ _ _ _ _ h0
    have hma' := (beta_moment_full_sound _ _ _ _ _ _ _ _ _ hma).2.2.2.2.2
    have hmb' := (beta_moment_full_sound _ _ _ _ _ _ _ _ _ hmb).2.2.2.2.2
    have hmaa' := (beta_moment_full_sound _ _ _ _ _ _ _ _ _ hmaa).2.2.2.2.2
    have hmab' := (beta_moment_full_sound _ _ _ _ _ _ _ _ _ hmab).2.2.2.2.2
    have hmbb' := (beta_moment_full_sound _ _ _ _ _ _ _ _ _ hmbb).2.2.2.2.2
    have hp1 := (psi_full_sound _ _ _ _ hpa).2
    have hp2 := (psi_full_sound _ _ _ _ hpb).2
    have hp3 := (psi_full_sound _ _ _ _ hps).2
    have ht1 := (trigamma_full_sound _ _ _ hta).2
    have ht2 := (trigamma_full_sound _ _ _ htb).2
    have ht3 := (trigamma_full_sound _ _ _ hts).2
    push_cast at hp3 ht3
    have hsa : (subBounds pa ps).encloses (scoreA a b) := sub_bounds_sound _ _ _ _ hp1 hp3
    have hsb : (subBounds pb ps).encloses (scoreB a b) := sub_bounds_sound _ _ _ _ hp2 hp3
    have hp' := (pow_full_sound _ _ _ _ hp).2
    have hq' := (pow_full_sound _ _ _ _ hq).2
    push_cast at hp' hq'
    have hpdf : f.encloses (betaPdf a b x) := (quotient_sound _ _ _ _ _ (product_sound _ _ _ _ hp' hq') (beta_norm_full_sound _ _ _ _ _ hz).2.2 hf).2
    have haa := second_shape_sound _ _ _ _ _ _ _ _ _ _ hm0 hma' hmaa' hsa (sub_bounds_sound _ _ _ _ ht1 ht3)
    have hbb := second_shape_sound _ _ _ _ _ _ _ _ _ _ hm0 hmb' hmbb' hsb (sub_bounds_sound _ _ _ _ ht2 ht3)
    have hab := cross_shape_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm0 hma' hmb' hmab' hsa hsb (neg_sound _ _ ht3)
    have hly' := (log_auto_sound _ _ _ hly).2
    push_cast at hly'
    have hlast := scale_sound f ((a-1)/x-(b-1)/(1-x)) _ hpdf
    push_cast at hlast
    refine ⟨ha,hb,hx.1,hx.2,?_,first_shape_sound _ _ _ _ _ _ hm0 hma' hsa,
      first_shape_sound _ _ _ _ _ _ hm0 hmb' hsb,hpdf,?_,?_,?_,
      product_sound _ _ _ _ hpdf (sub_bounds_sound _ _ _ _ (log_auto_sound _ _ _ hlx).2 hsa),
      product_sound _ _ _ _ hpdf (sub_bounds_sound _ _ _ _ hly' hsb),?_⟩
    · simpa only [beta_moment_zero] using hm0
    · convert haa using 1; unfold shapeAA; ring
    · simpa only [shapeAB,sub_neg_eq_add] using hab
    · convert hbb using 1; unfold shapeBB; ring
    · simpa only [mul_comm] using hlast
  next _ => contradiction

end AxiomADResearch.ShapeJetCertificates
