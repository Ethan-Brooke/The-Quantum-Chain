/-
name: APFVoid_AChangeThatDoesNotSeeWhereAWordIsCutAndAChangeThatUndoesAnother
title: A change that does not see where a word is cut, and a change that undoes another
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: slide, undoes. Both up to completed tests.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AChangeThatLeavesADecoderForEachLaterQuestionAndOneThatKeepsOneVisitApartFromNone
import Theorems.Thm_APFVoid_With_a_decoder_for_each_later_question_that_does_not_see_how_the_total_was_made_up_the_one_visit_is_carried_to_a_history_exactly_when_the_fourth_nought_holds

set_option autoImplicit false

noncomputable section

namespace Astra.Cut046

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

open RoundVoid096 (reversals check)

open Isolated046 (supplies)

/-- The comparison moves a division in one and the same word. The two
    uses of F remain, even when one part is the empty sequence. -/
def slide (F : Tape → Tape) :=
  ∀ p q : Tape, same (F p++F q) (F (p++q)++F [])

def undoes (G F : Tape → Tape) := ∀ p : Tape, same (G (F p)) p

end Astra.Cut046
