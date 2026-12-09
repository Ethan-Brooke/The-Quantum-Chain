import Definitions.Def_LawsOfForm_Arithmetic

set_option autoImplicit false

open LawsOfForm

namespace LawsOfFormProofs

theorem value_arrangement {a b : Form} (h : ArrangementEq a b) : value a = value b := by
  induction h <;> simp_all [value, Bool.or_assoc, Bool.or_comm]

theorem value_simplification {a b : Form} (h : Simplifies a b) : value a = value b := by
  induction h with
  | arrangement h => exact value_arrangement h
  | _ => simp_all [value, marked]

theorem value_normal (b : Bool) : value (normal b) = b := by
  cases b <;> rfl

end LawsOfFormProofs

open LawsOfFormProofs

theorem solution (a : Form) (u v : Bool)
    (hu : Simplifies a (normal u)) (hv : Simplifies a (normal v)) : u = v := by
  have hu' := value_simplification hu
  have hv' := value_simplification hv
  rw [value_normal] at hu' hv'
  exact hu'.symm.trans hv'

#print axioms solution
