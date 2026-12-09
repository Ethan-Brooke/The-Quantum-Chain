import Definitions.Def_LawsOfForm_Algebra
import Mathlib.Data.Finset.Basic

set_option autoImplicit false

namespace LawsOfForm

def depth : Expr → Nat
  | .blank => 0
  | .var _ => 0
  | .cross a => depth a + 1
  | .beside a b => max (depth a) (depth b)

def occurrences (x : Nat) : Expr → Nat
  | .blank => 0
  | .var y => if y = x then 1 else 0
  | .cross a => occurrences x a
  | .beside a b => occurrences x a + occurrences x b

def freeVars : Expr → Finset Nat
  | .blank => ∅
  | .var x => {x}
  | .cross a => freeVars a
  | .beside a b => freeVars a ∪ freeVars b

inductive ExprContext where
  | hole : ExprContext
  | cross : ExprContext → ExprContext
  | left : ExprContext → Expr → ExprContext
  | right : Expr → ExprContext → ExprContext

def fill : ExprContext → Expr → Expr
  | .hole, a => a
  | .cross c, a => .cross (fill c a)
  | .left c b, a => .beside (fill c a) b
  | .right b c, a => .beside b (fill c a)

end LawsOfForm
