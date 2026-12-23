/-
name: APFVoid_WhenTwoHistoriesHaveEveryLaterRunAlike
title: When two histories have every later run alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange the two members and then knock the first, Closet 8c27fc359, void/exchange-mates-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 futures: every later word of every kind is allowed after both histories or after neither.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheKeeperOfTheHeadingsWithOrWithoutTheSignOfTheTopLeftEntry
import Theorems.Thm_APFVoid_two_paid_keepers_one_of_the_headings_and_one_that_also_keeps_the_sign_of_the_top_left_entry_and_when_their_later_runs_are_alike

set_option autoImplicit false

namespace Astra.ExchangeMates316

open LawsOfForm APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Seeker.Frame194 (exchangeRoom exchangeWord swapCtx)

open Seeker.Meet317 (Local raw valNum)

open APFSib.JointSheets

open Astra.SumKeeper316 Astra.SumDetector316 Astra.Launch316

def futures (C : NNReal) (x : Room) (u v : Local) :=
  ∀ {k : Ctx} (test : Word Fr gTwo k),
    InClass C gTwo x ⟨k,u.append test⟩ ↔ InClass C gTwo x ⟨k,v.append test⟩

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

end Astra.ExchangeMates316
