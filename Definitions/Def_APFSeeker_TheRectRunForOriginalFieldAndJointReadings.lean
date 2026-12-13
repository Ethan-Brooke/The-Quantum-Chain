/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_TheRectRunForOriginalFieldAndJointReadings
title: Rect run in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, RectRun141.lean and its original source and build records.
statement: Defines rect run data for original field and joint readings, in the original packet's stated domain.
-/
import Definitions.Def_APFOne_AWaysCarryingThroughAnyLinksTheWorldsOwnStepsTickMakingCommonKnockAndTheOccupantsKnockTheirRunAndTheNumberHeldAloneRunAndReadThere
import Definitions.Def_APFOne_TheLoopCountOfAWaysLinksAroundASquareOfPlaces
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Seeker.RectRun141

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.MarkWorld APFSib.Links

open APFOne.AWaysCarrying APFOne.Quarter

def off (p : V3) (x y : ℤ) : V3 := ⟨p.x+x,p.y+y,p.z⟩

def zeroN : Num4 := ⟨0,0,0,0⟩

def unitN : Num4 := ⟨1,0,0,0⟩

def phase (a : ZMod 4) : Num4 := iPow a unitN

end Seeker.RectRun141
