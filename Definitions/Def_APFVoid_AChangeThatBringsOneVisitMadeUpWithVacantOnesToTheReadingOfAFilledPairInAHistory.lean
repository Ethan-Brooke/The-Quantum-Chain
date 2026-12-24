/-
name: APFVoid_AChangeThatBringsOneVisitMadeUpWithVacantOnesToTheReadingOfAFilledPairInAHistory
title: A change that brings one visit made up with vacant ones to the reading of a filled pair in a history
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: supplies. The reading is of completed tests.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoEqualPartsRunOnOnePairAndSetAgainstTheirDoubleAChangeThatKeepsTheLengthAndOneReadAfterThePartsHaveMerged
import Theorems.Thm_APFVoid_Three_tests_of_doubling_on_one_pair_hold_only_while_the_reference_has_room_so_a_run_of_two_rounds_or_more_fails_one_of_them_at_its_own_length

set_option autoImplicit false

noncomputable section

namespace Astra.Isolated046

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

open SingleReturn096 (single)

open Compare046 (afterMerge sizes checks)

open RoundVoid096 (reversals check)

/-- All future word tests with the whole spent prefix, including
    the original reference. -/
def supplies (t : Trace) (F : Tape → Tape) :=
  Spent096.same 2 (done (F (stretch t.length 1))) (finished t single single)

end Astra.Isolated046
