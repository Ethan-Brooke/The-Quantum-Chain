import Definitions.Def_LawsOfForm_Reentry

set_option autoImplicit false

namespace LawsOfForm
theorem finite_echelon (a b : Expr) (n : Nat) :
  Algebra (echelon a b n) (echelon a b 0) := by sorry
end LawsOfForm
