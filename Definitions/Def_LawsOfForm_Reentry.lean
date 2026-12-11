import Definitions.Def_LawsOfForm_Algebra

set_option autoImplicit false

namespace LawsOfForm

def memoryStep (a b state : Bool) : Bool := !(!(state || a) || b)

def memoryTrace (a b : Nat → Bool) (initial : Bool) : Nat → Bool
  | 0 => initial
  | t + 1 => memoryStep (a t) (b t) (memoryTrace a b initial t)

def oscillator (initial : Bool) : Nat → Bool
  | 0 => initial
  | t + 1 => !(oscillator initial t)

def echelon (a b : Expr) : Nat → Expr
  | 0 => .cross (.beside (.cross a) b)
  | n + 1 => .cross (.beside (.cross (.beside (echelon a b n) a)) b)

end LawsOfForm
