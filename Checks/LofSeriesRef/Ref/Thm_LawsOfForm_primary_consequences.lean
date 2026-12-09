import Definitions.Def_LawsOfForm_Algebra

set_option autoImplicit false

namespace LawsOfForm
theorem primary_consequences (a b c r : Expr) :
  Algebra (Expr.cross (Expr.cross a)) a ∧
  Algebra (Expr.beside (Expr.cross (Expr.beside a b)) b) (Expr.beside (Expr.cross a) b) ∧
  Algebra (Expr.beside eMarked a) eMarked ∧
  Algebra (Expr.beside (Expr.cross (Expr.beside (Expr.cross a) b)) a) a ∧
  Algebra (Expr.beside a a) a ∧
  Algebra (Expr.beside (Expr.cross (Expr.beside (Expr.cross a) (Expr.cross b))) (Expr.cross (Expr.beside (Expr.cross a) b))) a ∧
  Algebra (Expr.cross (Expr.beside (Expr.cross (Expr.beside (Expr.cross a) b)) c)) (Expr.beside (Expr.cross (Expr.beside a c)) (Expr.cross (Expr.beside (Expr.cross b) c))) ∧
  Algebra (Expr.cross (Expr.beside (Expr.cross a) (Expr.beside (Expr.cross (Expr.beside b r)) (Expr.cross (Expr.beside c r))))) (Expr.beside (Expr.cross (Expr.beside (Expr.cross a) (Expr.beside (Expr.cross b) (Expr.cross c)))) (Expr.cross (Expr.beside (Expr.cross a) (Expr.cross r)))) := by sorry
end LawsOfForm
