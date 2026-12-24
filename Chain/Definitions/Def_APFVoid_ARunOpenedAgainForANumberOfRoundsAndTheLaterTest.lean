/-
name: APFVoid_ARunOpenedAgainForANumberOfRoundsAndTheLaterTest
title: A run opened again for a number of rounds and the later test
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 045, the fourth nought and a single turned pair on 096 (Closet void/fourth-096), 23 December 2026, 17:14. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: upto, done, tryA, finalTest, trial, blank. On the load of nought and one on either side.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ALiveRunOfTheOriginalLineTheQuestionOfTheStopAndTheExchangeThatOpensItAgain
import Theorems.Thm_APFVoid_At_the_passed_stop_the_check_can_be_asked_again_at_no_change_and_one_free_exchange_of_the_cards_opens_the_line_for_a_further_run_on_the_same_load_and_the_same_records

set_option autoImplicit false

noncomputable section

namespace Astra.ReturnPass096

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

open Sweep096 (back path)

open Reopen096 (Live launched askStop flipWord)

open LevelTrial096 (load portsOf)

/-- n counts additional passes following the first successful reversal.
    No load is prepared a second time. -/
def upto (x y : Family) (p : List Try) : ℕ → W
  | 0 => (Once096.launch x y).append (path p)
  | n+1 => (((upto x y p n).append askStop).append flipWord).append (path p)

def done (x y : Family) (p : List Try) (n : ℕ) := (upto x y p n).append finish

def tryA := Selected096.tryOne a (some true)

def finalTest := tryA.append (tryA.append finish)

def trial (p : List Try) (n : ℕ) := (upto load load p n).append finalTest

def blank (w : W) := sSup (portsOf w true)=sSup (portsOf w false)

end Astra.ReturnPass096
