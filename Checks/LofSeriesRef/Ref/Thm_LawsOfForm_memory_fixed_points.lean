import Definitions.Def_LawsOfForm_Reentry

set_option autoImplicit false

namespace LawsOfForm
theorem memory_fixed_points (a b state : Bool) :
  (memoryStep a b state = state ↔
   (b = true ∧ state = false) ∨
   (b = false ∧ a = true ∧ state = true) ∨
   (b = false ∧ a = false)) ∧ !(!state) = state := by sorry
end LawsOfForm
