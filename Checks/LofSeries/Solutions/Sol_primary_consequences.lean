import Theorems.Thm_LawsOfForm_algebraic_completeness
import Definitions.Def_LawsOfForm_Algebra



set_option autoImplicit false

open LawsOfForm

theorem solution (a b c r : Expr) :
  Algebra (Expr.cross (Expr.cross a)) a ∧
  Algebra (Expr.beside (Expr.cross (Expr.beside a b)) b) (Expr.beside (Expr.cross a) b) ∧
  Algebra (Expr.beside eMarked a) eMarked ∧
  Algebra (Expr.beside (Expr.cross (Expr.beside (Expr.cross a) b)) a) a ∧
  Algebra (Expr.beside a a) a ∧
  Algebra (Expr.beside (Expr.cross (Expr.beside (Expr.cross a) (Expr.cross b))) (Expr.cross (Expr.beside (Expr.cross a) b))) a ∧
  Algebra (Expr.cross (Expr.beside (Expr.cross (Expr.beside (Expr.cross a) b)) c)) (Expr.beside (Expr.cross (Expr.beside a c)) (Expr.cross (Expr.beside (Expr.cross b) c))) ∧
  Algebra (Expr.cross (Expr.beside (Expr.cross a) (Expr.beside (Expr.cross (Expr.beside b r)) (Expr.cross (Expr.beside c r))))) (Expr.beside (Expr.cross (Expr.beside (Expr.cross a) (Expr.beside (Expr.cross b) (Expr.cross c)))) (Expr.cross (Expr.beside (Expr.cross a) (Expr.cross r)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals apply (LawsOfForm.algebraic_completeness _ _).2
  all_goals intro ρ
  all_goals simp only [eval, eMarked]
  all_goals cases eval ρ a <;> cases eval ρ b <;> cases eval ρ c <;> cases eval ρ r <;> decide

#print axioms solution
