import BinaryCurveJets
import Mathlib.Analysis.Calculus.FDeriv.Pi

namespace AxiomADResearch.FiniteLogReduction
open ScalarJetAlgebra ScalarJetPrimitives ScalarJetExpression BinaryCurveJets
open BinaryRangeReduction StableRangeCertificates
open Real Filter Set
open scoped BigOperators Topology
set_option maxHeartbeats 1500000

/-- A list (rather than a set) preserves multiplicity of repeated terms. -/
def shiftedSum {n : ℕ} (terms : List (Expr n)) (c : ℚ) : Expr n :=
  match terms with
  | [] => .lit 0
  | a::as => .plus (.unary .exp (.plus a (.lit (-c)))) (shiftedSum as c)

def shiftedLogSum {n : ℕ} (terms : List (Expr n)) (c : ℚ) : Expr n :=
  .plus (.lit c) (.unary .log (shiftedSum terms c))

noncomputable def expSum {n : ℕ} (terms : List (Expr n)) (f : Fin n → ℝ → ℝ) (t : ℝ) : ℝ :=
  (terms.map fun a => Real.exp (a.denote f t)).sum

theorem shifted_sum_denote {n : ℕ} (terms : List (Expr n)) (c : ℚ) (f : Fin n → ℝ → ℝ) (t : ℝ) :
    (shiftedSum terms c).denote f t = Real.exp (-(c:ℝ))*expSum terms f t := by
  induction terms with
  | nil => simp [shiftedSum,Expr.denote,expSum]
  | cons a as ih =>
    simp only [shiftedSum,Expr.denote,Unary.denote,Rat.cast_neg,ih,expSum,List.map_cons,List.sum_cons]
    rw [Real.exp_add]
    ring

theorem exp_sum_pos {n : ℕ} (terms : List (Expr n)) (f : Fin n → ℝ → ℝ) (t : ℝ)
    (hne : terms ≠ []) : 0 < expSum terms f t := by
  induction terms with
  | nil => contradiction
  | cons a as ih =>
    simp only [expSum,List.map_cons,List.sum_cons]
    cases as with
    | nil => simp [Real.exp_pos]
    | cons b bs =>
      have h := ih (by simp)
      exact add_pos (Real.exp_pos _) h

theorem shifted_log_sum_denote {n : ℕ} (terms : List (Expr n)) (c : ℚ) (f : Fin n → ℝ → ℝ) (t : ℝ)
    (hne : terms ≠ []) : (shiftedLogSum terms c).denote f t = Real.log (expSum terms f t) := by
  simp only [shiftedLogSum,Expr.denote,Unary.denote,shifted_sum_denote]
  rw [Real.log_mul (Real.exp_ne_zero _) (exp_sum_pos terms f t hne).ne',Real.log_exp]
  ring

/-- The anchor is an exact rational plan constant. It is not differentiated. -/
def logSumCertificate {n : ℕ} (terms : List (Expr n)) (c : ℚ) (p : Budget)
    (args : Fin n → ScalarJet Bounds) : Option (ScalarJet Bounds) :=
  if terms.isEmpty then none else (shiftedLogSum terms c).certify p args

theorem log_sum_empty_rejected {n : ℕ} (c : ℚ) (p : Budget) (args : Fin n → ScalarJet Bounds) :
    logSumCertificate [] c p args = none := rfl

theorem log_sum_certificate_sound {n : ℕ} (terms : List (Expr n)) (c : ℚ) (p : Budget)
    (f : Fin n → ℝ → ℝ) (x : ℝ) (j : Fin n → ScalarJet ℝ) (args : Fin n → ScalarJet Bounds)
    (hj : ∀ i, IsJet (f i) x (j i)) (hb : ∀ i, (args i).encloses (j i))
    (b : ScalarJet Bounds) (h : logSumCertificate terms c p args = some b) :
    terms ≠ [] ∧ ∃ v, IsJet (fun t => Real.log (expSum terms f t)) x v ∧ b.encloses v := by
  unfold logSumCertificate at h
  split at h
  next _ => contradiction
  next hne =>
    have ht : terms ≠ [] := by intro he; subst terms; simp at hne
    obtain ⟨v,hv,he⟩ := expression_sound _ p f x j args hj hb b h
    exact ⟨ht,v,jet_congr hv (Eventually.of_forall fun t => (shifted_log_sum_denote terms c f t ht).symm),he⟩

/-- Select the maximum certified upper endpoint across all terms. Starting
    with the first endpoint avoids an arbitrary zero anchor for negative data. -/
def anchorMax (a : ℚ) (as : List ℚ) : ℚ := as.foldr max a

theorem anchor_ge_seed (a : ℚ) (as : List ℚ) : a ≤ anchorMax a as := by
  induction as with
  | nil => exact le_rfl
  | cons b bs ih => exact ih.trans (le_max_right _ _)

theorem anchor_ge_mem (a b : ℚ) (as : List ℚ) (hb : b ∈ as) : b ≤ anchorMax a as := by
  induction as with
  | nil => simp at hb
  | cons c cs ih =>
    rcases List.mem_cons.mp hb with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

def termEndpoints {n : ℕ} (p : Budget) (args : Fin n → ScalarJet Bounds) :
    List (Expr n) → Option (List ℚ)
  | [] => some []
  | a::as => do
    let b ← a.certify p args
    let bs ← termEndpoints p args as
    pure (b.value.hi::bs)

theorem term_endpoints_sound {n : ℕ} (terms : List (Expr n)) (p : Budget)
    (f : Fin n → ℝ → ℝ) (x : ℝ) (j : Fin n → ScalarJet ℝ) (args : Fin n → ScalarJet Bounds)
    (hj : ∀ i, IsJet (f i) x (j i)) (hb : ∀ i, (args i).encloses (j i))
    (bs : List ℚ) (h : termEndpoints p args terms = some bs) :
    terms.length = bs.length ∧ ∀ a ∈ terms, ∃ q ∈ bs, a.denote f x ≤ (q:ℝ) := by
  induction terms generalizing bs with
  | nil => simp [termEndpoints] at h; subst bs; simp
  | cons a as ih =>
    simp only [termEndpoints] at h
    obtain ⟨b,hb',h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨qs,hqs,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.pure_def,Option.some.injEq] at h
    subst bs
    obtain ⟨hlen,hs⟩ := ih qs hqs
    obtain ⟨v,hv,he⟩ := expression_sound a p f x j args hj hb b hb'
    refine ⟨by simp [hlen],?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hm
    · exact ⟨b.value.hi,by simp,hv.value_eq ▸ he.1.2⟩
    · obtain ⟨q,hq,hl⟩ := hs u hm
      exact ⟨q,List.mem_cons_of_mem _ hq,hl⟩

def chooseAnchor (as : List ℚ) : Option ℚ :=
  match as with
  | [] => none
  | a::bs => some (anchorMax a bs)

theorem choose_anchor_sound (as : List ℚ) (c : ℚ) (h : chooseAnchor as = some c) :
    as ≠ [] ∧ ∀ a ∈ as, a ≤ c := by
  cases as with
  | nil => contradiction
  | cons a bs =>
    simp only [chooseAnchor,Option.some.injEq] at h
    subst c
    refine ⟨by simp,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hm
    · exact anchor_ge_seed _ _
    · exact anchor_ge_mem _ _ _ hm

def autoLogSum {n : ℕ} (terms : List (Expr n)) (p : Budget) (args : Fin n → ScalarJet Bounds) : Option (ScalarJet Bounds) := do
  let bs ← termEndpoints p args terms
  let c ← chooseAnchor bs
  logSumCertificate terms c p args

theorem auto_log_sum_empty {n : ℕ} (p : Budget) (args : Fin n → ScalarJet Bounds) :
    autoLogSum [] p args = none := rfl

theorem auto_log_sum_sound {n : ℕ} (terms : List (Expr n)) (p : Budget)
    (f : Fin n → ℝ → ℝ) (x : ℝ) (j : Fin n → ScalarJet ℝ) (args : Fin n → ScalarJet Bounds)
    (hj : ∀ i, IsJet (f i) x (j i)) (hb : ∀ i, (args i).encloses (j i))
    (b : ScalarJet Bounds) (h : autoLogSum terms p args = some b) :
    terms ≠ [] ∧ ∃ c : ℚ, (∀ a ∈ terms, a.denote f x ≤ (c:ℝ)) ∧
      ∃ v, IsJet (fun t => Real.log (expSum terms f t)) x v ∧ b.encloses v := by
  unfold autoLogSum at h
  obtain ⟨bs,hbs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hne,v,hv,he⟩ := log_sum_certificate_sound terms c p f x j args hj hb b h
  obtain ⟨_,hs⟩ := term_endpoints_sound terms p f x j args hj hb bs hbs
  obtain ⟨_,hm⟩ := choose_anchor_sound bs c hc
  refine ⟨hne,c,?_,v,hv,he⟩
  intro a ha
  obtain ⟨q,hq,hx⟩ := hs a ha
  exact hx.trans (by exact_mod_cast hm q hq)

/-- Active log weights and log likelihoods can be arbitrary expressions.
    Repeated mixture components are not deduplicated. -/
def mixtureTerms {n : ℕ} (terms : List (Expr n × Expr n)) : List (Expr n) :=
  terms.map fun p => .plus p.1 p.2

theorem mixture_exp_sum {n : ℕ} (terms : List (Expr n × Expr n)) (f : Fin n → ℝ → ℝ) (t : ℝ) :
    expSum (mixtureTerms terms) f t =
      (terms.map fun p => Real.exp (p.1.denote f t)*Real.exp (p.2.denote f t)).sum := by
  induction terms with
  | nil => rfl
  | cons a as ih =>
    simp only [mixtureTerms,expSum,List.map_cons,List.sum_cons,Expr.denote,Real.exp_add]
    exact congrArg (fun q => Real.exp (a.1.denote f t)*Real.exp (a.2.denote f t)+q) ih

def mixtureCertificate {n : ℕ} (terms : List (Expr n × Expr n)) (p : Budget)
    (args : Fin n → ScalarJet Bounds) : Option (ScalarJet Bounds) := autoLogSum (mixtureTerms terms) p args

theorem mixture_certificate_sound {n : ℕ} (terms : List (Expr n × Expr n)) (p : Budget)
    (f : Fin n → ℝ → ℝ) (x : ℝ) (j : Fin n → ScalarJet ℝ) (args : Fin n → ScalarJet Bounds)
    (hj : ∀ i, IsJet (f i) x (j i)) (hb : ∀ i, (args i).encloses (j i))
    (b : ScalarJet Bounds) (h : mixtureCertificate terms p args = some b) :
    terms ≠ [] ∧ ∃ v, IsJet (fun t => Real.log ((terms.map fun p => Real.exp (p.1.denote f t)*Real.exp (p.2.denote f t)).sum)) x v ∧ b.encloses v := by
  obtain ⟨hne,c,_,v,hv,he⟩ := auto_log_sum_sound _ p f x j args hj hb b h
  refine ⟨?_,v,?_,he⟩
  · intro hn; subst terms; exact hne rfl
  · apply jet_congr hv
    exact Eventually.of_forall fun t => congrArg Real.log (mixture_exp_sum terms f t).symm

theorem log_sum_admission_sound {n : ℕ} (terms : List (Expr n)) (p : Budget)
    (f : Fin n → ℝ → ℝ) (x : ℝ) (j : Fin n → ScalarJet ℝ) (args : Fin n → ScalarJet Bounds)
    (hj : ∀ i, IsJet (f i) x (j i)) (hb : ∀ i, (args i).encloses (j i))
    (b : ScalarJet Bounds) (h : autoLogSum terms p args = some b)
    (reported tol : ScalarJet ℚ) (ht : acceptJet b reported tol = true) :
    |(reported.value:ℝ)-Real.log (expSum terms f x)| ≤ (tol.value:ℝ) ∧
    |(reported.first:ℝ)-deriv (fun t => Real.log (expSum terms f t)) x| ≤ (tol.first:ℝ) ∧
    |(reported.second:ℝ)-deriv (deriv (fun t => Real.log (expSum terms f t))) x| ≤ (tol.second:ℝ) := by
  obtain ⟨_,_,_,v,hv,he⟩ := auto_log_sum_sound terms p f x j args hj hb b h
  obtain ⟨h0,h1,h2⟩ := accept_jet_sound b v reported tol he ht
  exact ⟨hv.value_eq ▸ h0,hv.first_deriv.deriv.symm ▸ h1,hv.second_deriv.deriv.symm ▸ h2⟩

end AxiomADResearch.FiniteLogReduction
