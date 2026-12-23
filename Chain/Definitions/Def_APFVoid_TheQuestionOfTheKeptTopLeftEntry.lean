/-
name: APFVoid_TheQuestionOfTheKeptTopLeftEntry
title: The question of the kept top left entry
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange and the cancellation it leaves, Closet de82b6d55, void/exchange-cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 showCarry, askCarry: hand the kept high digit of the top left entry to two cells, and read one of them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheHistoryThatKeepsAnArrayWithItsExchangeAdded
import Theorems.Thm_APFVoid_the_keeper_of_an_array_with_its_exchange_added_leaves_the_two_reference_sums_alike_for_every_later_run_when_those_sums_agree

set_option autoImplicit false

namespace Astra.ExchangeCancel316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Meet317

open Seeker.Dispatch (Room)

open Seeker.Knock132 Seeker.Self232 Seeker.Sheet222 Seeker.Keep233

open APFSib.JointSheets APFSib.TwoSums

open Astra.Cancel316 Astra.SumKeeper316

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

-- Positive alternatives for the saved high positive digit of the top-left entry.

def showCarry : Lead := (fun _ => .cross .blank,fun j =>
  if j=16 then .cross (tap 2 0 0) else if j=17 then tap 2 0 0 else .var (2+j.val))

def askCarry (d : Bool) := (wireAt showCarry).append (read d)

open Seeker.Domain089 (serveThenSettle89 afterService89)

open Seeker.Pair083 (named83)

open Astra.Launch316

end Astra.ExchangeCancel316
