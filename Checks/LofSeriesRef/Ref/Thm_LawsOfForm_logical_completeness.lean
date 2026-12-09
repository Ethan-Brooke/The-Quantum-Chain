import Definitions.Def_LawsOfForm_Logic

set_option autoImplicit false

namespace LawsOfForm
theorem logical_completeness (p q : Proposition) :
  Algebra (encode p) (encode q) ↔ ∀ ρ : Nat → Bool, truth ρ p = truth ρ q := by sorry
end LawsOfForm
