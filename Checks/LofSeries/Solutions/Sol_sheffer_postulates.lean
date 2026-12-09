import Theorems.Thm_LawsOfForm_algebraic_completeness
import Definitions.Def_LawsOfForm_Logic



set_option autoImplicit false

open LawsOfForm

theorem solution  :
  (¬ Algebra .blank eMarked) ∧
  (∀ a : Expr, Algebra (prime (prime a)) a) ∧
  (∀ a b : Expr, Algebra (stroke a (stroke b (prime b))) (prime a)) ∧
  (∀ a b c : Expr, Algebra (prime (stroke a (stroke b c))) (stroke (stroke (prime b) a) (stroke (prime c) a))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hh := (LawsOfForm.algebraic_completeness _ _).1 h (fun _ => false)
    change false = true at hh
    cases hh
  · intro a
    apply (LawsOfForm.algebraic_completeness _ _).2
    intro ρ
    simp only [prime, stroke, eval]
    cases eval ρ a <;> decide
  · intro a b
    apply (LawsOfForm.algebraic_completeness _ _).2
    intro ρ
    simp only [prime, stroke, eval]
    cases eval ρ a <;> cases eval ρ b <;> decide
  · intro a b c
    apply (LawsOfForm.algebraic_completeness _ _).2
    intro ρ
    simp only [prime, stroke, eval]
    cases eval ρ a <;> cases eval ρ b <;> cases eval ρ c <;> decide

#print axioms solution
