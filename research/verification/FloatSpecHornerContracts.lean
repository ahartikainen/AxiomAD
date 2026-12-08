import FloatSpecContracts
import CertifiedJetArithmetic

namespace AxiomADResearch.FloatSpecHornerContracts
open FloatSpecRoundingBudget CertifiedJetArithmetic

/-! Model-level certificates for the separate multiply/add Horner schedule.
    Coefficient and reduced-argument balls are explicit inputs. These
    theorems do not certify the Rust literals, native range reduction,
    overflow admission or the ISA implementation. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

noncomputable def horner (r s : ℝ) : List ℝ → ℝ
  | [] => s
  | c :: cs => horner r (s*r+c) cs

noncomputable def roundedHorner (p e : Int) (r s : ℝ) : List ℝ → ℝ
  | [] => s
  | c :: cs => roundedHorner p e r
      (roundNearest p e (roundNearest p e (s*r)+c)) cs

abbrev Coefficient := Σ c : ℝ, Ball c

noncomputable def step (p e : Int) (hp : 0 < p) (a : Ball s) (b : Ball r)
    (c : Ball k) : Ball (s*r+k) :=
  let m := mul a b ⟨roundNearest p e (a.center*b.center), budget p e (a.center*b.center), round_error p e hp _⟩
  add m c ⟨roundNearest p e (m.center+c.center), budget p e (m.center+c.center), round_error p e hp _⟩

theorem step_center (p e : Int) (hp : 0 < p) (a : Ball s) (b : Ball r)
    (c : Ball k) : (step p e hp a b c).center =
      roundNearest p e (roundNearest p e (a.center*b.center)+c.center) := rfl

/-- The radius is computed solely from reported values, local model budgets
    and supplied coefficient and argument radii. -/
theorem step_radius (p e : Int) (hp : 0 < p) (a : Ball s) (b : Ball r)
    (c : Ball k) : (step p e hp a b c).radius =
      budget p e (roundNearest p e (a.center*b.center)+c.center) +
      (budget p e (a.center*b.center) + |a.center| * b.radius +
        (|b.center|+b.radius)*a.radius) + c.radius := rfl

noncomputable def certify (p e : Int) (hp : 0 < p) (arg : Ball r)
    (seed : Ball s) (cs : List Coefficient) : Ball (horner r s (cs.map Sigma.fst)) :=
  match cs with
  | [] => seed
  | c :: rest => certify p e hp arg (step p e hp seed arg c.2) rest

set_option linter.preferSimp false in
/-- The reported centers follow the exact rounded Horner evaluation order. -/
theorem certify_center (p e : Int) (hp : 0 < p) (arg : Ball r)
    (seed : Ball s) (cs : List Coefficient) :
    (certify p e hp arg seed cs).center =
      roundedHorner p e arg.center seed.center (cs.map fun c => c.2.center) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [certify, List.map_cons, roundedHorner, ih, step_center]

theorem certify_sound (p e : Int) (hp : 0 < p) (arg : Ball r)
    (seed : Ball s) (cs : List Coefficient) :
    |roundedHorner p e arg.center seed.center (cs.map fun c => c.2.center) -
      horner r s (cs.map Sigma.fst)| ≤ (certify p e hp arg seed cs).radius := by
  rw [← certify_center p e hp arg seed cs]
  exact (certify p e hp arg seed cs).sound

/-- Compose a separately established approximation bound (e.g. the exact
    Taylor remainder) with the full rounded Horner schedule. -/
theorem approximation_bound (p e : Int) (hp : 0 < p) (arg : Ball r)
    (seed : Ball s) (cs : List Coefficient) (target truncation : ℝ)
    (ht : |horner r s (cs.map Sigma.fst) - target| ≤ truncation) :
    |roundedHorner p e arg.center seed.center (cs.map fun c => c.2.center) - target| ≤
      (certify p e hp arg seed cs).radius + truncation := by
  calc
    _ ≤ |roundedHorner p e arg.center seed.center (cs.map fun c => c.2.center) -
      horner r s (cs.map Sigma.fst)| + |horner r s (cs.map Sigma.fst) - target| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add (certify_sound p e hp arg seed cs) ht

/-- Account for the final power-of-two rescaling and its rounding. -/
theorem scaled_bound (p e : Int) (hp : 0 < p) (arg : Ball r)
    (seed : Ball s) (cs : List Coefficient) (target truncation : ℝ) (k : ℕ)
    (ht : |horner r s (cs.map Sigma.fst) - target| ≤ truncation) :
    let h := certify p e hp arg seed cs
    |roundNearest p e (h.center / 2^k) - target/2^k| ≤
      budget p e (h.center / 2^k) + (h.radius + truncation)/2^k := by
  dsimp only
  let h := certify p e hp arg seed cs
  have he := approximation_bound p e hp arg seed cs target truncation ht
  rw [← certify_center p e hp arg seed cs] at he
  calc
    _ ≤ |roundNearest p e (h.center/2^k) - h.center/2^k| +
        |h.center/2^k - target/2^k| := abs_sub_le _ _ _
    _ ≤ _ := by
      apply add_le_add (round_error p e hp _)
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ)<2^k)]
      exact div_le_div_of_nonneg_right he (by positivity)

end AxiomADResearch.FloatSpecHornerContracts
