/-
name: APFVoid_ARowOfTrialsWithAStopTestAtTheEnd
title: A row of trials with a stop test at the end
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: actions, launchLine, word, Visits, stack. Any finite row is offered.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheWordOfOneTrialWithItsFlight
import Theorems.Thm_APFVoid_One_trial_with_its_flight_runs_just_when_the_two_neighbours_may_meet_with_that_wait_and_leaves_the_line_with_the_two_exchanged_and_the_count_one_answer_on

set_option autoImplicit false

noncomputable section

namespace Astra.MeetAll096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open EmissionMultiplicity (W source kept)

open JointReading096 (finalRoom)

open JointFlight096 (Slot)

open Line096 LineWire096 ContactRun096

/-- The offered language is any finite sequence of the same local trials
    followed by a stop trial. No bound, order or target list of pairs. -/
def actions : List Try → W
  | [] => finish
  | u::us => (stepWord u).append (actions us)

def launchLine (t : Line) := (JointFlight096.route []).append (init t)

def word (t : Line) (us : List Try) : W := (launchLine t).append (actions us)

abbrev Visits := List (Seat × Seat)

def stack (e : Visits) (l : List Slot) := e.reverse.map obs ++ l

end Astra.MeetAll096
