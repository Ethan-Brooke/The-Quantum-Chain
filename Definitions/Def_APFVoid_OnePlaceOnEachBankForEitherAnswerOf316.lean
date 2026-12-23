/-
name: APFVoid_OnePlaceOnEachBankForEitherAnswerOf316
title: One place on each bank for either answer of 316
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the working record of the occupant, saturation and K1 studies of 20 and 21 December 2026, Closet void/occupant-foundation-history, filed on main 23 December (message 033); research, carried under record 196.
 Definitions are placed apart from theorems, and "private" is dropped where that needs it. No statement is changed.
status: definitions only.
statement: in words.
 pin, tap: the places and their questions. prefixWord, output: the history to the coarse reading, and its room.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_cells_statements_for_matched_circuit_tests
import Definitions.Def_APFSeeker_S316_ThreeEndingsOfAFixedFamilyAndTheExchangeAndCopyThatMergesTwoOfThem
import Theorems.Thm_APFSeeker_one_ending_kept_and_two_merged_by_a_fixed_exchange_and_copy_on_one_paid_history_with_every_later_answer_of_the_kept_one_the_same

set_option autoImplicit false

namespace Astra.CrossedControl316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315

open Astra.Apparatus316 Astra.RecordRefinement316

open Seeker.Families090 (cellTest90)

open Seeker.Reuse116 (remaining)

open APFOne.OccupiedFlight (charge)

open Seeker.Price086 (bill86)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

/-- On each physical bank use a positive cell for either answer. -/
def pin (right kept : Bool) : Fin 18 :=
  if right then (if kept then 17 else 12) else (if kept then 8 else 3)

def tap (right kept : Bool) : Offer := Seeker.Cells151.readCell (.inr (pin right kept))

def prefixWord (w : Offer) (s : Room) (i : Ending) :=
  (history (afterB w s) s i).append coarseWord

def output (s : Room) (i : Ending) := coarseRoom (finish s i)

end Astra.CrossedControl316
