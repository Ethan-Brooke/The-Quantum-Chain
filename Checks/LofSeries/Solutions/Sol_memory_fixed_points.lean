
import Definitions.Def_LawsOfForm_Reentry

set_option autoImplicit false

open LawsOfForm


theorem solution (a b state : Bool) :
  (memoryStep a b state = state ↔
   (b = true ∧ state = false) ∨
   (b = false ∧ a = true ∧ state = true) ∨
   (b = false ∧ a = false)) ∧ !(!state) = state := by
  cases a <;> cases b <;> cases state <;> decide

#print axioms solution
