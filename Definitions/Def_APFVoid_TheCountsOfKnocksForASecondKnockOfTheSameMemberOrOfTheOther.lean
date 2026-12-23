/-
name: APFVoid_TheCountsOfKnocksForASecondKnockOfTheSameMemberOrOfTheOther
title: The counts of knocks for a second knock of the same member or of the other
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 firstCount, secondCount: how many knocks each member has had. again: the whole prepared word after both.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_OneFurtherKnockOfEitherMemberAndArraysTheSameUpToChangingTheTwoOver
import Theorems.Thm_APFVoid_two_histories_that_exchange_tells_apart_only_at_the_middle_meet_at_the_next_knock_so_a_way_back_for_both_forces_one_shared_turn

set_option autoImplicit false

namespace Astra.StripReturn316

open APFSib.JointSheets Astra.SumKeeper316

open LawsOfForm APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Seeker.Frame194 (exchangeRoom exchangeWord swapCtx)

open Seeker.Meet317 (Local raw)

open Astra.ExchangeMates316 Astra.KnockAfterKeeper316 Astra.SumDetector316

/-- Follow the first member once. At the second knock either continue with
    that member or turn the other one. These are existing executable words. -/
def firstCount (other : Bool) : Count := if other then 1 else 2

def secondCount (other : Bool) : Count := if other then 1 else 0

def again (w : Local) (i : Bool) := watched true (early w (firstCount i) (secondCount i))

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

end Astra.StripReturn316
