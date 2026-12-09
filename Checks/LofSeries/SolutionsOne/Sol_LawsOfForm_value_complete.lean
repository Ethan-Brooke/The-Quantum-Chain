import Definitions.Def_LawsOfForm_Arithmetic
import Theorems.Thm_LawsOfForm_form

set_option autoImplicit false

open LawsOfForm

namespace LawsOfFormProofs

theorem value_arrangement {a b : Form} (h : ArrangementEq a b) : value a = value b := by
  induction h <;> simp_all [value, Bool.or_assoc, Bool.or_comm]

theorem value_simplification {a b : Form} (h : Simplifies a b) : value a = value b := by
  induction h with
  | arrangement h => exact value_arrangement h
  | _ => simp_all [value, marked]

theorem value_calculation {a b : Form} (h : Calculates a b) : value a = value b := by
  induction h with
  | simplify h => exact value_simplification h
  | _ => simp_all

theorem value_normal (b : Bool) : value (normal b) = b := by
  cases b <;> rfl

end LawsOfFormProofs

open LawsOfFormProofs

theorem solution (a b : Form) : Calculates a b ↔ value a = value b := by
  constructor
  · exact value_calculation
  · intro h
    obtain ⟨u, hu⟩ := LawsOfForm.form a
    obtain ⟨v, hv⟩ := LawsOfForm.form b
    have hua : value a = u := (value_simplification hu).trans (value_normal u)
    have hvb : value b = v := (value_simplification hv).trans (value_normal v)
    have huv : u = v := hua.symm.trans (h.trans hvb)
    rw [← huv] at hv
    exact .trans (.simplify hu) (.symm (.simplify hv))

#print axioms solution
