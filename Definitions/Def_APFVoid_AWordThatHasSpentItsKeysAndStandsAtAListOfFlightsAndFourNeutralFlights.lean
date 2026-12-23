/-
name: APFVoid_AWordThatHasSpentItsKeysAndStandsAtAListOfFlightsAndFourNeutralFlights
title: A word that has spent its keys and stands at a list of flights and four neutral flights
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 041, what a single occupants re-entry decides on 096 (Closet void/reentry-096), 23 December 2026, 15:25. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Ends, coast, silent. No member is looked at on the way.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AWireThatTurnsEveryPlaceOfTheLineAtOnce
import Theorems.Thm_APFVoid_A_wire_that_turns_every_place_of_the_line_by_one_knock_at_once_leaves_all_four_meetings_still_to_come_after_any_number_of_turns_and_the_room_can_be_cleared_at_three_units

set_option autoImplicit false

noncomputable section

namespace Astra.SameStop096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open JointReading096 (Family grid finalRoom measured unit)

open JointFlight096 (Slot leg route code)

open TwoInputs096 (Phase)

open CommonLine096 (played atCut)

/-- Spent-prefix semantics for comparing arbitrary realized paths. -/
def Ends (w : W) (l : List Slot) : Prop :=
  Executes step w source (finalRoom l) ∧ charge w=keys

def coast (w : W) : ℕ → W
  | 0 => w
  | n+1 => (coast w n).append (leg none)

/-- Four neutral flights after erasure. No member is consulted on this suffix. -/
def silent (a b : Family) (n : ℕ) : W := coast ((played a b n).append HeldRoute096.clean) 4

end Astra.SameStop096
