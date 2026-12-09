
import Definitions.Def_LawsOfForm_Reentry

set_option autoImplicit false

open LawsOfForm


theorem solution (a b : Nat → Bool) (initial : Bool) (t : Nat) :
  (b t = true → memoryTrace a b initial (t + 1) = false) ∧
  (b t = false → a t = true → memoryTrace a b initial (t + 1) = true) ∧
  (b t = false → a t = false → memoryTrace a b initial (t + 1) = memoryTrace a b initial t) := by
  simp only [memoryTrace, memoryStep]
  cases ha : a t <;> cases hb : b t <;> simp_all

#print axioms solution
