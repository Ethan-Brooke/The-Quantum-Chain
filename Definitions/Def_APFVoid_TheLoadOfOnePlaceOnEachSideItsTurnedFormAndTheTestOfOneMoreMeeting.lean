/-
name: APFVoid_TheLoadOfOnePlaceOnEachSideItsTurnedFormAndTheTestOfOneMoreMeeting
title: The load of one place on each side, its turned form, and the test of one more meeting
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 045, the fourth nought and a single turned pair on 096 (Closet void/fourth-096), 23 December 2026, 17:14. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: single, turned, test, result. And the line it fills.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_FurtherMeetingsMadeAtThePassedStopWithTheCheckPutBeforeAndAfterEach
import Theorems.Thm_APFVoid_With_the_three_reversal_noughts_the_fourth_holds_exactly_when_some_load_gives_the_answer_of_a_single_meeting_of_the_first_pair_so_a_doubled_run_may_be_undone_and_miss_it
import Theorems.Thm_APFVoid_With_the_stop_check_passed_before_and_after_every_further_meeting_and_no_card_moved_a_run_can_still_make_four_more_meetings_and_fail_the_fourth_nought

set_option autoImplicit false

noncomputable section

namespace Astra.SingleReturn096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open OpenContact096 (read)

open LevelTrial096 (portsOf load)

open ReturnPass096 (blank)

open Reopen096 (Live)

open Sweep096 (back)

open AtStop096 (endAt base)

open CommonLine096 (spin rise)

open HeldPortGate (applyWire)

def single : Family := [0]

def turned : Family := [1]

def test (p : List Try) (t : Trace) : W :=
  (((base single single p t).append (applyWire spin)).append
    (AtStop096.again turned turned a)).append finish

def result (t : Trace) : List Slot :=
  some (1,1)::slots (t++block) single single

end Astra.SingleReturn096
