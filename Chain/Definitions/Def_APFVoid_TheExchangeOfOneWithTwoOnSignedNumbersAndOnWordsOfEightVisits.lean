/-
name: APFVoid_TheExchangeOfOneWithTwoOnSignedNumbersAndOnWordsOfEightVisits
title: The exchange of one with two on signed numbers and on words of eight visits
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: swap, alt. All others stay.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoWordsAlikeInCompletedTestsAWordOfForwardAndVacantVisitsOfAGivenLengthAndTheWordTurnedOver
import Theorems.Thm_APFVoid_Two_words_of_visits_read_alike_in_every_test_of_four_records_exactly_when_they_have_the_same_number_of_visits_and_the_same_signed_excess_and_every_excess_up_to_it_is_had

set_option autoImplicit false

noncomputable section

namespace Astra.Exchange046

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

open Lone096 (Tap Tape cell done val)

open Lone096.Tap

open Balance046 (same exactSame together stretch value rev opposite)

open ReturnPass096 (blank)

/-- An assignment of alternative executed words at reference width eight.
    It is not asserted to be one post-delivery operation. -/
def swap (k : ℤ) : ℤ :=
  if k=1 then 2 else if k=2 then 1 else
  if k= -1 then -2 else if k= -2 then -1 else k

def alt (p : Tape) := Balance046.form 8 (swap (val p))

end Astra.Exchange046
