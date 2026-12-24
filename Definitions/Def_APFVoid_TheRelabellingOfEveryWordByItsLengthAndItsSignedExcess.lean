/-
name: APFVoid_TheRelabellingOfEveryWordByItsLengthAndItsSignedExcess
title: The relabelling of every word by its length and its signed excess
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 046, one encounter, a vacant visit and the empty history on 096 (Closet void/primitive-096), 23 December 2026, 17:59. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: left, right, width, change. With its table of lengths.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_OneAndOneAndTwoAndNoughtAfterTheExchange
import Definitions.Def_APFVoid_AChangeThatDoesNotSeeWhereAWordIsCutAndAChangeThatUndoesAnother
import Theorems.Thm_APFVoid_After_the_exchange_of_one_with_two_the_two_ways_of_making_up_the_same_total_stand_apart_and_one_question_of_the_signal_at_seventy_four_tells_them_at_four_records
import Theorems.Thm_APFVoid_A_change_of_words_and_its_undoing_that_do_not_see_where_a_word_is_cut_in_two_keep_the_number_of_visits_and_carry_one_visit_only_to_a_history_with_the_fourth_nought

set_option autoImplicit false

noncomputable section

namespace Astra.AllPairs046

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

open Exchange046 (swap)

open Balance046 (form shown bound)

/-- Relabel the full signed family. On readings of absolute value one,
    match widths 1,2,... to 9,2,...,8,10,... for absolute value two.
    This is an assignment of alternative words, not one common suffix. -/
def left (n : ℕ) := if n=1 then 9 else if 9≤n then n+1 else n

def right (n : ℕ) := if n=9 then 1 else if 10≤n then n-1 else n

def width (n : ℕ) (k : ℤ) :=
  if k=1 ∨ k= -1 then left n else if k=2 ∨ k= -2 then right n else n

def change (p : Tape) := form (width p.length (val p)) (swap (val p))

end Astra.AllPairs046
