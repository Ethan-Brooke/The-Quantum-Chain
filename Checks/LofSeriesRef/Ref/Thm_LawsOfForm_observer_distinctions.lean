import Definitions.Def_LawsOfForm_Observer

set_option autoImplicit false

namespace LawsOfForm
theorem observer_distinctions (i j : Fin 4) (h : i ≠ j) :
  ∃ ρ : Nat → Bool, eval ρ (observerView i (.var 0) (.var 1) (.var 2)) ≠ eval ρ (observerView j (.var 0) (.var 1) (.var 2)) := by sorry
end LawsOfForm
