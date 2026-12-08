module
public import HypergeometricArgumentJets

@[expose] public section
namespace AxiomADResearch.Round58HypergeometricAdmission
open scoped BigOperators

/-- The reported number may be the exact rational decoding of a machine word.
    Both approximation and rounding error are checked independently. -/
def acceptBall (mid radius reported tol : ℚ) : Bool :=
  decide (0 ≤ radius ∧ |reported-mid|+radius ≤ tol)

theorem accept_ball_sound (mid radius reported tol : ℚ) (x : ℝ)
    (hx : |x-(mid:ℝ)| ≤ (radius:ℝ))
    (h : acceptBall mid radius reported tol = true) :
    |(reported:ℝ)-x| ≤ (tol:ℝ) := by
  have hq : 0 ≤ radius ∧ |reported-mid|+radius ≤ tol := of_decide_eq_true h
  have hr : |(reported:ℝ)-(mid:ℝ)|+(radius:ℝ) ≤ (tol:ℝ) := by exact_mod_cast hq.2
  calc
    _ = |((reported:ℝ)-(mid:ℝ))+((mid:ℝ)-x)| := by congr 1; ring
    _ ≤ |(reported:ℝ)-(mid:ℝ)|+|(mid:ℝ)-x| := abs_add_le _ _
    _ ≤ (tol:ℝ) := by rw [abs_sub_comm (mid:ℝ) x]; linarith

open HypergeometricSeriesCertificates HypergeometricArgumentJets

/-- Reuse each exact term once instead of recomputing every prefix. -/
def partialAndTerm (a b c z : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0,1)
  | n+1 =>
    let (p,t) := partialAndTerm a b c z n
    (p+t, t*((a+n)*(b+n)*z/((c+n)*(n+1))))

theorem partial_and_term_eq (a b c z : ℚ) (n : ℕ) :
    partialAndTerm a b c z n = (∑ k ∈ Finset.range n, term a b c z k, term a b c z n) := by
  induction n with
  | zero => simp [partialAndTerm,term]
  | succ n ih => simp [partialAndTerm,ih,Finset.sum_range_succ,term]

def certifyFast (a b c z : ℚ) (n : ℕ) : Option (ℚ × ℚ) :=
  let r := ratio a b z n
  if 0 < c ∧ 0 < n ∧ r < 1 then
    let (p,t) := partialAndTerm a b c z n
    some (p,|t|/(1-r))
  else none

theorem certify_fast_eq (a b c z : ℚ) (n : ℕ) : certifyFast a b c z n = certify a b c z n := by
  simp [certifyFast,certify,partial_and_term_eq]

def certifyJetFast (a b c z : ℚ) (n : ℕ) : Option ((ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ)) := do
  if |z| < 1 then
    let v ← certifyFast a b c z n
    let d ← certifyFast (a+1) (b+1) (c+1) z n
    let h ← certifyFast (a+2) (b+2) (c+2) z n
    pure (v,scaleBall (a*b/c) d,scaleBall ((a*b/c)*((a+1)*(b+1)/(c+1))) h)
  else none

theorem certify_jet_fast_eq (a b c z : ℚ) (n : ℕ) :
    certifyJetFast a b c z n = certifyJet a b c z n := by
  simp [certifyJetFast,certifyJet,certify_fast_eq]

/-- All three components of a native 2F1 argument jet are checked against
    the exact-rational series and the proved infinite-tail enclosure. -/
def accept2F1 (a b c z : ℚ) (n : ℕ) (v d h tv td th : ℚ) : Bool :=
  match certifyJetFast a b c z n with
  | none => false
  | some (bv,bd,bh) => acceptBall bv.1 bv.2 v tv &&
      acceptBall bd.1 bd.2 d td && acceptBall bh.1 bh.2 h th

theorem accept_2f1_sound (a b c z : ℚ) (n : ℕ) (v d h tv td th : ℚ)
    (ok : accept2F1 a b c z n v d h tv td th = true) :
    let f := ordinaryHypergeometric (𝔸 := ℝ) (a:ℝ) (b:ℝ) (c:ℝ)
    |(v:ℝ)-f z| ≤ (tv:ℝ) ∧ |(d:ℝ)-deriv f z| ≤ (td:ℝ) ∧
      |(h:ℝ)-deriv (deriv f) z| ≤ (th:ℝ) := by
  dsimp only
  unfold accept2F1 at ok
  rw [certify_jet_fast_eq] at ok
  split at ok
  next _ => contradiction
  next bv bd bh he =>
    obtain ⟨hv,hd,hh⟩ := HypergeometricArgumentJets.certify_jet_sound _ _ _ _ _ _ _ _ he
    simp only [Bool.and_eq_true] at ok
    exact ⟨accept_ball_sound _ _ _ _ _ hv ok.1.1,
      accept_ball_sound _ _ _ _ _ hd ok.1.2, accept_ball_sound _ _ _ _ _ hh ok.2⟩

end AxiomADResearch.Round58HypergeometricAdmission
