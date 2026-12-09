import Definitions.Def_LawsOfForm_Algebra

set_option autoImplicit false

namespace LawsOfForm
theorem cross_transposition (a b r x y : Expr) :
  Algebra (Expr.cross (Expr.beside (Expr.cross (Expr.beside (Expr.cross b) (Expr.cross r))) (Expr.beside (Expr.cross (Expr.beside (Expr.cross a) (Expr.cross r))) (Expr.beside (Expr.cross (Expr.beside (Expr.cross x) r)) (Expr.cross (Expr.beside (Expr.cross y) r)))))) (Expr.beside (Expr.cross (Expr.beside (Expr.cross r) (Expr.beside a b))) (Expr.cross (Expr.beside r (Expr.beside x y)))) := by sorry
end LawsOfForm
