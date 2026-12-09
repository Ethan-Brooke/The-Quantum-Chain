import Definitions.Def_LawsOfForm_Arithmetic

set_option autoImplicit false

namespace LawsOfForm

theorem agreement (a : Form) (u v : Bool)
    (hu : Simplifies a (normal u)) (hv : Simplifies a (normal v)) : u = v := by sorry

end LawsOfForm
