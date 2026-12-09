import Definitions.Def_LawsOfForm_Logic

set_option autoImplicit false

namespace LawsOfForm
theorem sheffer_postulates  :
  (¬ Algebra .blank eMarked) ∧
  (∀ a : Expr, Algebra (prime (prime a)) a) ∧
  (∀ a b : Expr, Algebra (stroke a (stroke b (prime b))) (prime a)) ∧
  (∀ a b c : Expr, Algebra (prime (stroke a (stroke b c))) (stroke (stroke (prime b) a) (stroke (prime c) a))) := by sorry
end LawsOfForm
