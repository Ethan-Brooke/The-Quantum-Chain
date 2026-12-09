import Definitions.Def_LawsOfForm_Arithmetic

set_option autoImplicit false

namespace LawsOfForm

theorem distinction (a b : Form)
    (ha : Calculates .blank a) (hb : Calculates marked b) : value a ≠ value b := by sorry

end LawsOfForm
