import Theorems.Thm_LawsOfForm_algebraic_completeness
import Definitions.Def_LawsOfForm_Algebra



set_option autoImplicit false

open LawsOfForm

theorem solution (a b r x y : Expr) :
  Algebra (Expr.cross (Expr.beside (Expr.cross (Expr.beside (Expr.cross b) (Expr.cross r))) (Expr.beside (Expr.cross (Expr.beside (Expr.cross a) (Expr.cross r))) (Expr.beside (Expr.cross (Expr.beside (Expr.cross x) r)) (Expr.cross (Expr.beside (Expr.cross y) r)))))) (Expr.beside (Expr.cross (Expr.beside (Expr.cross r) (Expr.beside a b))) (Expr.cross (Expr.beside r (Expr.beside x y)))) := by
  apply (LawsOfForm.algebraic_completeness _ _).2
  intro ρ
  simp only [eval]
  cases eval ρ a <;> cases eval ρ b <;> cases eval ρ r <;> cases eval ρ x <;> cases eval ρ y <;> decide

#print axioms solution
