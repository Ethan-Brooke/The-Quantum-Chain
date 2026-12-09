import Definitions.Def_LawsOfForm_Arithmetic

set_option autoImplicit false

open LawsOfForm

namespace LawsOfFormProofs

theorem normalizes (a : Form) : Simplifies a (normal (value a)) := by
  induction a with
  | blank => exact .refl _
  | cross a ih =>
    apply Simplifies.trans (Simplifies.cross ih)
    change Simplifies (.cross (normal (value a))) (normal (!(value a)))
    cases h : value a
    · exact .refl _
    · exact .order
  | beside a b iha ihb =>
    apply Simplifies.trans (Simplifies.left b iha)
    apply Simplifies.trans (Simplifies.right (normal (value a)) ihb)
    change Simplifies (.beside (normal (value a)) (normal (value b))) (normal (value a || value b))
    cases ha : value a <;> cases hb : value b
    · exact .arrangement (.unit _)
    · exact .arrangement (.unit _)
    · exact .arrangement (.trans (.comm _ _) (.unit _))
    · exact .number

end LawsOfFormProofs

open LawsOfFormProofs

theorem solution (a : Form) : ∃ b : Bool, Simplifies a (normal b) := by
  exact ⟨value a, LawsOfFormProofs.normalizes a⟩

#print axioms solution
