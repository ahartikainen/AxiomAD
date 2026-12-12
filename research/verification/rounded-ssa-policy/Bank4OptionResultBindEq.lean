import Aeneas.Std.WP

/-! Compositional equality of Aeneas weakest preconditions. No native L4 certification. -/
namespace AxiomADBatch.L4Bank4
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
open Aeneas Aeneas.Std Result

theorem option_result_bind_eq {α β : Type} {m : Result (Option α)} {k : α → Result (Option β)}
    {r : Option α} {f : α → Option β} (hm : m ⦃ o => o = r ⦄)
    (hk : ∀ a, k a ⦃ o => o = f a ⦄) :
    (do let o ← m; match o with | none => ok none | some a => k a) ⦃ o => o = r.bind f ⦄ := by
  apply WP.spec_bind hm
  intro o ho
  subst o
  cases r with
  | none => exact (WP.spec_ok _).mpr rfl
  | some a => exact hk a

end AxiomADBatch.L4Bank4
