import Theorems.Thm_LawsOfForm_algebraic_completeness
import Theorems.Thm_LawsOfForm_propositional_translation
import Definitions.Def_LawsOfForm_Logic



set_option autoImplicit false

open LawsOfForm

theorem solution (p q : Proposition) :
  Algebra (encode p) (encode q) ↔ ∀ ρ : Nat → Bool, truth ρ p = truth ρ q := by
  rw [LawsOfForm.algebraic_completeness]
  unfold Valid
  simp only [LawsOfForm.propositional_translation]

#print axioms solution
