/-
name: APFVoid_TheOriginalDoubleKnockWithItsFieldTurnAndRunsOfIt
title: The original double knock with its field turn and runs of it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 041, what a single occupants re-entry decides on 096 (Closet void/reentry-096), 23 December 2026, 15:25. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: body, history, spun, surface, bypass. And the room after it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AQuestionOfTheTwoPhasesAskedAtTheEndAndTheMirrorSign
import Definitions.Def_APFVoid_AWordThatHasSpentItsKeysAndStandsAtAListOfFlightsAndFourNeutralFlights
import Theorems.Thm_APFVoid_On_two_held_banks_the_usual_sign_changes_at_every_common_knock_and_the_mirror_never_does_and_a_sign_that_must_change_at_each_is_one_that_either_single_knock_changes_alike
import Theorems.Thm_APFVoid_If_one_family_is_a_member_with_its_reverse_then_skipping_every_meeting_and_waiting_four_flights_leaves_the_very_same_room_and_the_same_paid_futures_as_the_full_run

set_option autoImplicit false

noncomputable section

namespace Astra.OriginalBoth096

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWaysGrid (JField)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Knock132 (after)

open Seeker.Prepare150 (atPhase advance)

open Seeker.Past245 (coupled spinCost)

open TwoInputs096 (Phase Pair lamp)

open EmissionMultiplicity (W source kept)

open JointReading096 (finalRoom)

open Banks096 (onBoth held)

open ReadTurn096 (mirror askFor)

/-- One original primitive, including the field turn. -/
def body (s : Room) : Room := act (.knockBoth (0,0)) s

def history (p : Pair) : ℕ → W
  | 0 => Banks096.trial p 0
  | n+1 => (history p n).append coupled

def spun (p : Pair) (n : ℕ) := body^[n] (Banks096.bank p 0)

def surface (n : ℕ) : Room :=
  (((finalRoom []).1.1,turnField^[n] (finalRoom []).1.2),kept.2)

def bypass (p : Pair) (n : ℕ) := (history p n).append HeldRoute096.clean

end Astra.OriginalBoth096
