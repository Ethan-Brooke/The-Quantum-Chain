import Definitions.Def_LawsOfForm_Algebra
import Mathlib.Data.Fin.Basic

set_option autoImplicit false

namespace LawsOfForm

def observerView (root : Fin 4) (a b c : Expr) : Expr :=
  match root.val with
  | 0 => .beside (.cross (.beside (.cross b) (.cross c))) a
  | 1 => .beside (.cross b) (.beside (.cross c) (.cross a))
  | 2 => .beside (.cross (.beside (.cross a) (.cross c))) b
  | _ => .beside (.cross (.beside (.cross a) (.cross b))) c

end LawsOfForm
