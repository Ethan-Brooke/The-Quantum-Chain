import Definitions.Def_LawsOfForm_Algebra

set_option autoImplicit false

namespace LawsOfForm
theorem initials_independent  :
  (¬ AlgebraBy true false (transpositionL (.var 0) (.var 1) (.var 2)) (transpositionR (.var 0) (.var 1) (.var 2))) ∧
  (¬ AlgebraBy false true (positionL (.var 0)) .blank) := by sorry
end LawsOfForm
