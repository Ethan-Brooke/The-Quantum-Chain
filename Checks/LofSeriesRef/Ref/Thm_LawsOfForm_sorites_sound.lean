import Definitions.Def_LawsOfForm_Logic

set_option autoImplicit false

namespace LawsOfForm
theorem sorites_sound {α : Type} (n : Nat) (classes : Fin (n + 1) → α → Prop) (h : InclusionChain n classes) :
  (∀ x : α, classes 0 x → classes (Fin.last n) x) ∧
  (∀ P : α → Prop, (∃ x : α, classes 0 x ∧ P x) → ∃ x : α, classes (Fin.last n) x ∧ P x) := by sorry
end LawsOfForm
