import Definitions.Def_LawsOfForm_Modulator

set_option autoImplicit false

namespace LawsOfForm
theorem modulator_division (hold : Nat) (hhold : 4 ≤ hold) :
  (∀ (s : Fin 8 → Bool), eightStep false s = s → ∀ k : Nat,
    sampledTrace eightStep hold s (k + 4) 7 = sampledTrace eightStep hold s k 7 ∧
    sampledTrace eightStep hold s (k + 2) 7 = !(sampledTrace eightStep hold s k 7) ∧
    sampledTrace eightStep hold s (k + 1) 7 = sampledTrace eightStep hold s k 3) ∧
  (∀ (s : Fin 6 → Bool), sixStep false s = s → ∀ k : Nat,
    sampledTrace sixStep hold s (k + 4) 5 = sampledTrace sixStep hold s k 5 ∧
    sampledTrace sixStep hold s (k + 2) 5 = !(sampledTrace sixStep hold s k 5)) ∧
  (∃ s : Fin 8 → Bool, eightStep false s = s) ∧
  (∃ s : Fin 6 → Bool, sixStep false s = s) := by sorry
end LawsOfForm
