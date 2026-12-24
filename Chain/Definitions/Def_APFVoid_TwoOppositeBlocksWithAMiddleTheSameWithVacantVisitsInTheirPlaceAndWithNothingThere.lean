/-
name: APFVoid_TwoOppositeBlocksWithAMiddleTheSameWithVacantVisitsInTheirPlaceAndWithNothingThere
title: Two opposite blocks with a middle, the same with vacant visits in their place, and with nothing there
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 052, does the original merge on 096 forget a cancelled pair (Closet void/forget-096), 23 December 2026, 20:22. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: full, slots, short. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AFamilyWithAReadingAndItsOppositePutBeforeItAndTheWordAControllerEndsWith
import Theorems.Thm_APFVoid_On_held_rings_a_controller_on_the_three_paid_keys_that_hides_one_reading_put_in_with_its_opposite_at_four_epsilon_makes_every_list_of_readings_alike_at_every_budget

set_option autoImplicit false

noncomputable section

namespace Astra.Vacant052

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open Lone096 (Tap Tape add play done val cell)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open JointReading096 (finalRoom)

open LineWire096 (finish)

open LiveRounds096 (three four)

open Local046 (suffix)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal firstLap secondLap)

open TwoWaysGrid (JField tickFirst tickSecond)

open Reopen096 (Live)

open SingleReturn096 (single)

open Sweep096 (back)

open NativeGuard096 (data)

open Flight047 (R S)

open Erase047 (writes)

open Seeker.Cells151 (residual)

open Balance046 (opposite rev)

open Later048 (later time)

open LevelTrial096 (portsOf)

/-- Two opposite blocks, separated by an arbitrary middle. -/
def full (a b c s : Tape) := a ++ s ++ b ++ rev s ++ c

def slots (a b c s : Tape) := a ++ later s.length b ++ later s.length c

def short (a b c : Tape) := a ++ b ++ c

end Astra.Vacant052
