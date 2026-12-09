import Theorems.Thm_LawsOfForm_value_complete
import Definitions.Def_LawsOfForm_Algebra

set_option autoImplicit false

open LawsOfForm


theorem solution (p q r : Form) :
  Calculates (Form.cross (Form.beside (Form.cross p) p)) Form.blank ∧
  Calculates (Form.cross (Form.beside (Form.cross (Form.beside p r)) (Form.cross (Form.beside q r)))) (Form.beside (Form.cross (Form.beside (Form.cross p) (Form.cross q))) r) := by
  constructor
  all_goals apply (LawsOfForm.value_complete _ _).2
  all_goals simp only [value]
  all_goals cases value p <;> cases value q <;> cases value r <;> decide

#print axioms solution
