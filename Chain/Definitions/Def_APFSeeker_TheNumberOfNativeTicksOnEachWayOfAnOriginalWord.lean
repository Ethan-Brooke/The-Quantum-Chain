/-
APF research tree candidate, December 11, 2026
name: APFSeeker_TheNumberOfNativeTicksOnEachWayOfAnOriginalWord
title: The native ticks attributed to each field coordinate in a complete typed word
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the original native fragments and the grid height.
statement: Count each way's actual ticks and bound the occupied field by the height in that coordinate.
-/
import Definitions.Def_APFSeeker_TheTwoSeparateClockLapsOnTheOriginalJointField

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
namespace Seeker.Travel131

def gridTicks (first : Bool) : {g h : GCtx} → TiedGrid.Fr g h → ℕ
  | _, _, .rd _ _ _ _ => 0
  | _, _, .rdPair _ _ _ => 0
  | _, _, .mk _ _ _ _ => 0
  | _, _, .mkPair _ _ _ => 0
  | _, _, .tick1 _ => if first then 1 else 0
  | _, _, .tick2 _ => if first then 0 else 1

def ticksIn (first : Bool) : {g h : Ctx} → Fr g h → ℕ
  | _, _, .grid _ f => gridTicks first f
  | _, _, .marks _ _ => 0
  | _, _, .knockBoth _ => 0

def ticks (first : Bool) : {g h : Ctx} → Word Fr g h → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons f w => ticksIn first f + ticks first w

/-- The modulator place count at every cut, including the launch and finish. -/
def arities : {g h : Ctx} → Word Fr g h → List ℕ
  | g, _, .nil _ => [g.2.dims.1 + 1]
  | g, _, .cons _ w => (g.2.dims.1 + 1) :: arities w

def bounded (first : Bool) (n : ℤ) (F : TwoWaysGrid.JField) : Prop :=
  ∀ p q, n < (if first then Coupling.height p else Coupling.height q) → F p q = TwoWaysGrid.zeroJ

end Seeker.Travel131
