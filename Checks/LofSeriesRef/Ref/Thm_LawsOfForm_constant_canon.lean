import Definitions.Def_LawsOfForm_Canonical

set_option autoImplicit false

namespace LawsOfForm
theorem constant_canon (e : Expr) :
  ∃ f : Expr, Algebra e f ∧ depth f ≤ 2 ∧ freeVars f ⊆ freeVars e := by sorry
end LawsOfForm
