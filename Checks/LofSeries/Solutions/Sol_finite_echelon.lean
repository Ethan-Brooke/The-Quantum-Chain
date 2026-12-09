import Theorems.Thm_LawsOfForm_algebraic_completeness
import Definitions.Def_LawsOfForm_Reentry



set_option autoImplicit false

open LawsOfForm

theorem solution (a b : Expr) (n : Nat) :
  Algebra (echelon a b n) (echelon a b 0) := by
  apply (LawsOfForm.algebraic_completeness _ _).2
  intro ρ
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [echelon, eval] at ih ⊢
      rw [ih]
      cases eval ρ a <;> cases eval ρ b <;> decide

#print axioms solution
