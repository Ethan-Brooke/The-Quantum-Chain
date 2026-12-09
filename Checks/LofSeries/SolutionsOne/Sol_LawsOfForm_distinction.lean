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

theorem value_calculation {a b : Form} (h : Calculates a b) : value a = value b := by
  induction h with
  | simplify h => exact value_simplification h
  | _ => simp_all

end LawsOfFormProofs

open LawsOfFormProofs

theorem solution (a b : Form)
    (ha : Calculates .blank a) (hb : Calculates marked b) : value a ≠ value b := by
  have ha' := value_calculation ha
  have hb' := value_calculation hb
  simp only [value, marked, Bool.not_false] at ha' hb'
  rw [← ha', ← hb']
  decide

#print axioms solution
