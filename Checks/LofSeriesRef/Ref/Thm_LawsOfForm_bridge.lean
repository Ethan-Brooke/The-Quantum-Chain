import Definitions.Def_LawsOfForm_Algebra

set_option autoImplicit false

namespace LawsOfForm
theorem bridge (a b : Expr) (x : Nat) :
  Algebra (replaceVar x .blank a) (replaceVar x .blank b) →
  Algebra (replaceVar x eMarked a) (replaceVar x eMarked b) → Algebra a b := by sorry
end LawsOfForm
