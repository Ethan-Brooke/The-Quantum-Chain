import Definitions.Def_LawsOfForm_Reentry

set_option autoImplicit false

namespace LawsOfForm
theorem oscillation  :
  (¬ ∃ b : Bool, b = !b) ∧
  (∀ (initial : Bool) (t : Nat), oscillator initial (t + 2) = oscillator initial t ∧ oscillator initial (t + 1) ≠ oscillator initial t) ∧
  (∀ t : Nat, (oscillator false t || oscillator true t) = true) := by sorry
end LawsOfForm
