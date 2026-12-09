import NativeExactArithmeticProof
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace AxiomADResearch.NativeExactArithmeticCalculus
open Aeneas Aeneas.Std Result native_guards exact_arithmetic NativeExactArithmeticProof
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def line (x d : ℝ) (t : ℝ) := x+t*d

theorem line_derivative (x d t : ℝ) : HasDerivAt (line x d) d t := by
  convert (hasDerivAt_const t x).add ((hasDerivAt_id t).mul_const d) using 1
  all_goals first | rfl | simp [line, id_eq]

/-- The two gradient fields are partial derivatives on the admitted domain.
    Their derivatives along a line are precisely the two HVP coordinates. -/
def BinaryCalculus (f ga gb : ℝ → ℝ → ℝ) (x y dx dy v t g h ha hb : ℝ) : Prop :=
  v = f x y ∧ g = ga x y ∧ h = gb x y ∧
  HasDerivAt (fun z => f z y) g x ∧
  HasDerivAt (fun z => f x z) h y ∧
  HasDerivAt (fun s => f (line x dx s) (line y dy s)) t 0 ∧
  HasDerivAt (fun s => ga (line x dx s) (line y dy s)) ha 0 ∧
  HasDerivAt (fun s => gb (line x dx s) (line y dy s)) hb 0

def UnaryCalculus (f g : ℝ → ℝ) (x dx v t slope h : ℝ) : Prop :=
  v = f x ∧ slope = g x ∧ HasDerivAt f slope x ∧
  HasDerivAt (fun s => f (line x dx s)) t 0 ∧
  HasDerivAt (fun s => g (line x dx s)) h 0

theorem add_calculus (x y dx dy : ℝ) :
    BinaryCalculus (·+·) (fun _ _ => 1) (fun _ _ => 1)
      x y dx dy (x+y) (dx+dy) 1 1 0 0 := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · convert (hasDerivAt_id x).add (hasDerivAt_const x y) using 1
    all_goals first | rfl | simp [line,id_eq]
  · convert (hasDerivAt_const y x).add (hasDerivAt_id y) using 1
    all_goals first | rfl | simp [line,id_eq]
  · exact (line_derivative x dx 0).add (line_derivative y dy 0)
  · exact hasDerivAt_const 0 (1:ℝ)
  · exact hasDerivAt_const 0 (1:ℝ)

theorem sub_calculus (x y dx dy : ℝ) :
    BinaryCalculus (·-·) (fun _ _ => 1) (fun _ _ => -1)
      x y dx dy (x-y) (dx-dy) 1 (-1) 0 0 := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · convert (hasDerivAt_id x).sub (hasDerivAt_const x y) using 1
    all_goals first | rfl | simp [line,id_eq]
  · convert (hasDerivAt_const y x).sub (hasDerivAt_id y) using 1
    all_goals first | rfl | simp [line,id_eq]
  · exact (line_derivative x dx 0).sub (line_derivative y dy 0)
  · exact hasDerivAt_const 0 (1:ℝ)
  · exact hasDerivAt_const 0 (-1:ℝ)

theorem mul_calculus (x y dx dy : ℝ) :
    BinaryCalculus (·*·) (fun _ b => b) (fun a _ => a)
      x y dx dy (x*y) (dx*y+x*dy) y x dy dx := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · simpa using (hasDerivAt_id x).mul_const y
  · simpa using (hasDerivAt_id y).const_mul x
  · convert (line_derivative x dx 0).mul (line_derivative y dy 0) using 1
    simp [line]
  · exact line_derivative y dy 0
  · exact line_derivative x dx 0

theorem square_calculus (x dx : ℝ) :
    UnaryCalculus (fun a => a*a) (fun a => 2*a) x dx (x*x) (2*x*dx) (2*x) (2*dx) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
    · rfl
    · change 2*x = 1*x+x*1
      ring
  · convert (line_derivative x dx 0).mul (line_derivative x dx 0) using 1
    simp [line]
    ring
  · exact (line_derivative x dx 0).const_mul 2

theorem reciprocal_calculus (x dx : ℝ) (hx : x ≠ 0) :
    UnaryCalculus (fun a => 1/a) (fun a => -1/a^2) x dx (1/x) (-dx/x^2) (-1/x^2) (2*dx/x^3) := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · convert (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id x) hx using 1
    all_goals first | rfl | simp [id_eq]
  · have h0 : line x dx 0 ≠ 0 := by simpa [line] using hx
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).div (line_derivative x dx 0) h0 using 1
    simp [line]
  · have h0 : (line x dx 0)^2 ≠ 0 := by simpa [line] using pow_ne_zero 2 hx
    convert (hasDerivAt_const (0:ℝ) (-1:ℝ)).div ((line_derivative x dx 0).pow 2) h0 using 1
    simp [line]
    field_simp [hx]

theorem div_calculus (x y dx dy : ℝ) (hy : y ≠ 0) :
    BinaryCalculus (·/·) (fun _ b => 1/b) (fun a b => -a/b^2)
      x y dx dy (x/y) ((1/y)*dx-(x/y^2)*dy) (1/y) (-x/y^2)
      (-dy/y^2) (-dx/y^2+2*x*dy/y^3) := by
  refine ⟨rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · simpa using (hasDerivAt_id x).div_const y
  · convert (hasDerivAt_const y x).div (hasDerivAt_id y) hy using 1
    all_goals first | rfl | simp [id_eq]
  · have h0 : line y dy 0 ≠ 0 := by simpa [line] using hy
    convert (line_derivative x dx 0).div (line_derivative y dy 0) h0 using 1
    simp [line]
    field_simp [hy]
  · have h0 : line y dy 0 ≠ 0 := by simpa [line] using hy
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).div (line_derivative y dy 0) h0 using 1
    simp [line]
  · have h0 : (line y dy 0)^2 ≠ 0 := by simpa [line] using pow_ne_zero 2 hy
    convert (line_derivative x dx 0).neg.div ((line_derivative y dy 0).pow 2) h0 using 1
    simp [line]
    field_simp [hy]

/-- Explicitly relate the fields of the rational outputs to real calculus. -/
def BinaryMeaning (f ga gb : ℝ → ℝ → ℝ) (x y dx dy : ℚ) (m : BinaryModel) : Prop :=
  BinaryCalculus f ga gb x y dx dy m.value m.tangent m.gradient_a m.gradient_b m.hvp_a m.hvp_b

def UnaryMeaning (f g : ℝ → ℝ) (x dx : ℚ) (m : UnaryModel) : Prop :=
  UnaryCalculus f g x dx m.value m.tangent m.gradient m.hvp

def BinaryRealPost (domain : ℚ → ℚ → Prop) (model : ℚ → ℚ → ℚ → ℚ → BinaryModel)
    (f ga gb : ℝ → ℝ → ℝ) (a b da db : U64) (r : Option BinaryJet) : Prop :=
  ∀ j, r = some j → ∃ x y dx dy : ℚ,
    wordDecode a = some x ∧ wordDecode b = some y ∧
    wordDecode da = some dx ∧ wordDecode db = some dy ∧ domain x y ∧
    BinaryResult j (model x y dx dy) ∧ BinaryMeaning f ga gb x y dx dy (model x y dx dy)

def UnaryRealPost (domain : ℚ → Prop) (model : ℚ → ℚ → UnaryModel)
    (f g : ℝ → ℝ) (a da : U64) (r : Option UnaryJet) : Prop :=
  ∀ j, r = some j → ∃ x dx : ℚ,
    wordDecode a = some x ∧ wordDecode da = some dx ∧ domain x ∧
    UnaryResult j (model x dx) ∧ UnaryMeaning f g x dx (model x dx)

theorem binary_compose {domain : ℚ → ℚ → Prop} {model : ℚ → ℚ → ℚ → ℚ → BinaryModel}
    {f ga gb : ℝ → ℝ → ℝ} {a b da db : U64} {r : Option BinaryJet}
    (hr : BinaryPost domain model a b da db r)
    (hm : ∀ x y dx dy, domain x y → BinaryMeaning f ga gb x y dx dy (model x y dx dy)) :
    BinaryRealPost domain model f ga gb a b da db r := by
  intro j hj
  obtain ⟨x,y,dx,dy,hx,hy,hdx,hdy,hd,hresult⟩ := hr j hj
  exact ⟨x,y,dx,dy,hx,hy,hdx,hdy,hd,hresult,hm x y dx dy hd⟩

theorem unary_compose {domain : ℚ → Prop} {model : ℚ → ℚ → UnaryModel}
    {f g : ℝ → ℝ} {a da : U64} {r : Option UnaryJet}
    (hr : UnaryPost domain model a da r)
    (hm : ∀ x dx, domain x → UnaryMeaning f g x dx (model x dx)) :
    UnaryRealPost domain model f g a da r := by
  intro j hj
  obtain ⟨x,dx,hx,hdx,hd,hresult⟩ := hr j hj
  exact ⟨x,dx,hx,hdx,hd,hresult,hm x dx hd⟩

theorem exact_add_refinement (a b da db : U64) : exact_add_jet a b da db ⦃ r =>
    BinaryRealPost everywhere addModel (·+·) (fun _ _ => 1) (fun _ _ => 1) a b da db r ⦄ := by
  apply WP.spec_mono (exact_add_jet_spec a b da db)
  intro r hr
  apply binary_compose hr
  intro x y dx dy _
  simpa [BinaryMeaning,addModel] using add_calculus x y dx dy

theorem exact_sub_refinement (a b da db : U64) : exact_sub_jet a b da db ⦃ r =>
    BinaryRealPost everywhere subModel (·-·) (fun _ _ => 1) (fun _ _ => -1) a b da db r ⦄ := by
  apply WP.spec_mono (exact_sub_jet_spec a b da db)
  intro r hr
  apply binary_compose hr
  intro x y dx dy _
  simpa [BinaryMeaning,subModel] using sub_calculus x y dx dy

theorem exact_mul_refinement (a b da db : U64) : exact_mul_jet a b da db ⦃ r =>
    BinaryRealPost everywhere mulModel (·*·) (fun _ y => y) (fun x _ => x) a b da db r ⦄ := by
  apply WP.spec_mono (exact_mul_jet_spec a b da db)
  intro r hr
  apply binary_compose hr
  intro x y dx dy _
  simpa [BinaryMeaning,mulModel] using mul_calculus x y dx dy

theorem exact_square_refinement (a da : U64) : exact_square_jet a da ⦃ r =>
    UnaryRealPost (fun _ => True) squareModel (fun a => a*a) (fun a => 2*a) a da r ⦄ := by
  apply WP.spec_mono (exact_square_jet_spec a da)
  intro r hr
  apply unary_compose hr
  intro x dx _
  simpa [UnaryMeaning,squareModel] using square_calculus x dx

theorem exact_reciprocal_refinement (a da : U64) : exact_reciprocal_jet a da ⦃ r =>
    UnaryRealPost (fun x => x ≠ 0) reciprocalModel (fun a => 1/a) (fun a => -1/a^2) a da r ⦄ := by
  apply WP.spec_mono (exact_reciprocal_jet_spec a da)
  intro r hr
  apply unary_compose hr
  intro x dx hx
  have h : (x:ℝ) ≠ 0 := by exact_mod_cast hx
  simpa [UnaryMeaning,reciprocalModel] using reciprocal_calculus x dx h

theorem exact_div_refinement (a b da db : U64) : exact_div_jet a b da db ⦃ r =>
    BinaryRealPost (fun _ y => y ≠ 0) divModel (·/·) (fun _ y => 1/y) (fun x y => -x/y^2) a b da db r ⦄ := by
  apply WP.spec_mono (exact_div_jet_spec a b da db)
  intro r hr
  apply binary_compose hr
  intro x y dx dy hy
  have h : (y:ℝ) ≠ 0 := by exact_mod_cast hy
  simpa [BinaryMeaning,divModel] using div_calculus x y dx dy h

end AxiomADResearch.NativeExactArithmeticCalculus
