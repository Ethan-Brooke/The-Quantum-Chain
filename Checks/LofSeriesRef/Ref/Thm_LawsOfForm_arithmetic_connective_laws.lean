import Definitions.Def_LawsOfForm_Algebra

set_option autoImplicit false

namespace LawsOfForm
theorem arithmetic_connective_laws (p q r : Form) :
  Calculates (Form.cross (Form.beside (Form.cross p) p)) Form.blank ∧
  Calculates (Form.cross (Form.beside (Form.cross (Form.beside p r)) (Form.cross (Form.beside q r)))) (Form.beside (Form.cross (Form.beside (Form.cross p) (Form.cross q))) r) := by sorry
end LawsOfForm
