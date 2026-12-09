import Definitions.Def_LawsOfForm_Reentry

set_option autoImplicit false

namespace LawsOfForm
theorem memory_control (a b : Nat → Bool) (initial : Bool) (t : Nat) :
  (b t = true → memoryTrace a b initial (t + 1) = false) ∧
  (b t = false → a t = true → memoryTrace a b initial (t + 1) = true) ∧
  (b t = false → a t = false → memoryTrace a b initial (t + 1) = memoryTrace a b initial t) := by sorry
end LawsOfForm
