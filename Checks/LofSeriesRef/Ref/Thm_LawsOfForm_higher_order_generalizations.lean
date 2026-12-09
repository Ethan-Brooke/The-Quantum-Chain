import Definitions.Def_LawsOfForm_Canonical

set_option autoImplicit false

namespace LawsOfForm
theorem higher_order_generalizations  :
  (∀ (xs : List Expr) (r : Expr), Algebra (.beside (.cross (join (xs.map Expr.cross))) r) (.cross (join (xs.map (fun a => Expr.cross (.beside a r)))))) ∧
  (∀ (xs : List Expr) (a r : Expr), Algebra (.cross (.beside (.cross a) (join (xs.map (fun b => Expr.cross (.beside b r)))))) (.beside (.cross (.beside (.cross a) (join (xs.map Expr.cross)))) (.cross (.beside (.cross a) (.cross r))))) ∧
  (∀ (as xs : List Expr) (r : Expr), Algebra (.cross (.beside (join (as.map (fun a => Expr.cross (.beside (.cross a) (.cross r))))) (join (xs.map (fun x => Expr.cross (.beside (.cross x) r)))))) (.beside (.cross (.beside (.cross r) (join as))) (.cross (.beside r (join xs))))) ∧
  (∀ (context : ExprContext) (x g : Expr), Algebra (.beside (fill context (.beside x g)) g) (.beside (fill context x) g)) := by sorry
end LawsOfForm
