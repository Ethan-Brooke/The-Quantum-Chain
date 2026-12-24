/-
name: APFVoid_ARunFollowedByAWholeRunOnTheTurnedPair
title: A run followed by a whole run on the turned pair
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 045, the fourth nought and a single turned pair on 096 (Closet void/fourth-096), 23 December 2026, 17:14. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: both, hits. With the line the two fill.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheLoadOfOnePlaceOnEachSideItsTurnedFormAndTheTestOfOneMoreMeeting
import Theorems.Thm_APFVoid_With_one_place_filled_on_each_side_a_turn_of_both_cards_and_one_more_meeting_of_that_pair_give_nought_exactly_when_no_further_round_was_made

set_option autoImplicit false

noncomputable section

namespace Astra.Rerun096

open APFPaper1.Continuation APFOne

open EmissionMultiplicity (source W)

open FourChecks096 (Trace a)

open JointReading096 (finalRoom measured)

open LiveRounds096 (three four block)

open Line096 (Pass Try)

open Complete096 (input)

open SingleReturn096 (single turned turn)

open SameStop096 (Ends)

open Reopen096 (flipWord)

open OpenContact096 (read sign advance zero)

open Diagonal096 (slots)

open ReturnPass096 (blank)

open AtStop096 (watch base)

open HeldPortGate (applyWire)

open CommonLine096 (spin)

/-- Run the same kind of service again on the turned vacancy load. In
    contrast to the once-only negative probe, this includes the whole
    second sweep and any chosen extra visits. Only one launch. -/
def both (p q : List Try) (t u : Trace) : W :=
  let w := (((base single single p t).append (applyWire spin)).append
    flipWord).append (Sweep096.path q)
  (watch w turned turned u).append LineWire096.finish

def hits (t u : Trace) :=
  slots (u++block) turned turned ++ slots (t++block) single single

end Astra.Rerun096
