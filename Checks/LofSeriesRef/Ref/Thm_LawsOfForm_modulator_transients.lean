import Definitions.Def_LawsOfForm_Modulator

set_option autoImplicit false

namespace LawsOfForm
theorem modulator_transients (s : Fin 6 → Bool) (hold : Nat) (hhold : 4 ≤ hold) (hs : sixStep false s = s) :
  (∀ k : Nat, sampledTrace sixStep hold s k 4 = sampledTrace sixStep hold s k 2) ∧
  (∃ t : Nat, t < 4 * hold ∧ tickTrace sixStep hold s t 4 ≠ tickTrace sixStep hold s t 2) := by sorry
end LawsOfForm
