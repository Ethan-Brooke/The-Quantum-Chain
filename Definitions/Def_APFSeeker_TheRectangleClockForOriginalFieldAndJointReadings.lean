/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_TheRectangleClockForOriginalFieldAndJointReadings
title: Rectangle clock in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, RectangleClock141.lean and its original source and build records.
statement: The two orientations of the two three-tick rectangular arms.
-/
import Theorems.Thm_APFOne_six_ticks_on_the_tube_read_one_part_at_home_and_the_cyclic_clock_excludes_that_word
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld

set_option autoImplicit false

namespace Seeker.RectangleClock141

open APFOne APFPaper1.Continuation

/-- The axis passed to the linked first-way relay by each original fragment. -/
def gridFirstAxis : {g h : APFPaper6.TiedGrid.Ctx} →
    APFPaper6.TiedGrid.Fr g h → Option (Fin 3)
  | _, _, .tick1 c => some (c.1 + 1)
  | _, _, .tick2 _ => none
  | _, _, .rd _ _ _ _ => none
  | _, _, .rdPair _ _ _ => none
  | _, _, .mk _ _ _ _ => none
  | _, _, .mkPair _ _ _ => none

def firstAxis : {g h : Ctx} → Fr g h → Option (Fin 3)
  | _, _, .grid _ f => gridFirstAxis f
  | _, _, .marks _ _ => none
  | _, _, .knockBoth _ => none

def firstTicks : {g h : Ctx} → Word Fr g h → List (Fin 3)
  | _, _, .nil _ => []
  | _, _, .cons f w => (firstAxis f).toList ++ firstTicks w

def follows (k : Fin 3) : List (Fin 3) → Bool
  | [] => true
  | a :: tail => (a == k + 1) && follows a tail

/-- The two orientations of the two three-tick rectangular arms. -/
def rectangleArm (s : List (Fin 3)) : Prop :=
  s = [0,1,1] ∨ s = [1,1,0] ∨ s = [0,0,1] ∨ s = [1,0,0]

end Seeker.RectangleClock141
