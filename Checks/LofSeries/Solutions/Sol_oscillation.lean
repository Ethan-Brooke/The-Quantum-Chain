
import Definitions.Def_LawsOfForm_Reentry

set_option autoImplicit false

open LawsOfForm


theorem solution  :
  (¬ ∃ b : Bool, b = !b) ∧
  (∀ (initial : Bool) (t : Nat), oscillator initial (t + 2) = oscillator initial t ∧ oscillator initial (t + 1) ≠ oscillator initial t) ∧
  (∀ t : Nat, (oscillator false t || oscillator true t) = true) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, h⟩
    cases b <;> simp at h
  · intro initial t
    constructor
    · simp [oscillator]
    · simp only [oscillator]
      cases oscillator initial t <;> decide
  · intro t
    have h : oscillator true t = !(oscillator false t) := by
      induction t with
      | zero => rfl
      | succ t ih => simp only [oscillator, ih]
    rw [h]
    cases oscillator false t <;> decide

#print axioms solution
