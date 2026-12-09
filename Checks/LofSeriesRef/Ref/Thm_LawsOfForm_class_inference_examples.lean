import Definitions.Def_LawsOfForm_Logic

set_option autoImplicit false

namespace LawsOfForm
theorem class_inference_examples  :
  (∀ {α : Type} (F G L : α → Prop),
    ((∀ x, F x → G x) ∧ (∀ x, G x ∧ L x → F x) ∧ (∀ x, ¬ (L x ∧ F x))) ↔
    ((∀ x, F x → G x) ∧ (∀ x, ¬ (G x ∧ L x)))) ∧
  (∀ {α : Type} (A B C : α → Prop),
    ((∀ x, A x → B x) → (∃ x, A x ∧ ¬ C x) → ∃ x, B x ∧ ¬ C x) ∧
    ((∀ x, B x → C x) → (∃ x, A x ∧ ¬ C x) → ∃ x, A x ∧ ¬ B x)) ∧
  (∃ A B C : Bool → Prop, (∃ x, A x ∧ B x) ∧ (∃ x, B x ∧ C x) ∧ ¬ (∃ x, A x ∧ C x)) := by sorry
end LawsOfForm
