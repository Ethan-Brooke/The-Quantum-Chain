/-
name: APFVoid_FurtherMeetingsMadeAtThePassedStopWithTheCheckPutBeforeAndAfterEach
title: Further meetings made at the passed stop, with the check put before and after each
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 045, the fourth nought and a single turned pair on 096 (Closet void/fourth-096), 23 December 2026, 17:14. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: exchanged, again, watch, base, endAt. The cards stay as they are.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARunOpenedAgainForANumberOfRoundsAndTheLaterTest
import Theorems.Thm_APFVoid_Every_full_directed_run_of_one_round_gives_the_fourth_nought_when_the_later_test_is_put_before_clearing_and_a_run_opened_again_for_further_rounds_does_not

set_option autoImplicit false

noncomputable section

namespace Astra.AtStop096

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

open Sweep096 (back)

open Reopen096 (Live checked askStop)

open Selected096 (contact)

open JointFlight096 (code)

open NativeGuard096 (data)

open ReturnPass096 (upto)

open LevelTrial096 (load)

def exchanged (i : Site) : Site := (i.2,i.1)

def again (x y : Family) (i : Site) :=
  Selected096.tryOne (exchanged i) (arm (contact (exchanged i) (back x y)))

/-- The exact same positive stop check is made both before extra trials
    and after every one. No card is moved during the extra trials. -/
def watch (w : W) (x y : Family) : Trace → W
  | [] => w.append askStop
  | i::t => ((watch w x y t).append (again x y i)).append askStop

def base (x y : Family) (p : List Try) (t : Trace) :=
  watch (upto x y p 0) x y t

def endAt (x y : Family) (p : List Try) (t : Trace) :=
  (base x y p t).append finish

end Astra.AtStop096
