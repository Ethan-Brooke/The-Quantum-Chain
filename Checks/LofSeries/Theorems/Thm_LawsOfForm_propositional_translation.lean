
import Definitions.Def_LawsOfForm_Logic

set_option autoImplicit false

open LawsOfForm


theorem LawsOfForm.propositional_translation (p : Proposition) (ρ : Nat → Bool) :
  eval ρ (encode p) = truth ρ p := by
  induction p with
  | atom x => rfl
  | neg p ih => simp [encode, truth, eval, ih]
  | disj p q ihp ihq => simp [encode, truth, eval, ihp, ihq]
  | conj p q ihp ihq =>
      simp only [encode, truth, eval, ihp, ihq]
      cases truth ρ p <;> cases truth ρ q <;> decide
  | implies p q ihp ihq => simp [encode, truth, eval, ihp, ihq]


