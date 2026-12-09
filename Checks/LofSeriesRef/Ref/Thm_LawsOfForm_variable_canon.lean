import Definitions.Def_LawsOfForm_Canonical

set_option autoImplicit false

namespace LawsOfForm
theorem variable_canon (e : Expr) (v : Nat) :
  ∃ f : Expr, Algebra e f ∧ occurrences v f ≤ 2 ∧ freeVars f ⊆ freeVars e := by sorry
end LawsOfForm
