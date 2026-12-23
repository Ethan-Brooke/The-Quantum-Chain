/-
name: APFVoid_TheKeeperThenAnyNumberOfWholeServicesThenTheQuestion
title: The keeper, then any number of whole services, then the question
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original keeper requires of the two reference sums, Closet 3c1fa86c9, void/reference-duty-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. again: the word. final: the state it leaves.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_repeated_original_services_retain_each_interior_cell_and_the_same_three_keys
import Definitions.Def_APFVoid_TheRegisteredKeeperTheWordThatMakesEachSumAndTheQuestionAskedAfterIt
import Theorems.Thm_APFVoid_the_registered_keeper_run_on_the_finished_sum_changes_no_later_run_and_the_same_question_still_tells_the_two_sums_apart

set_option autoImplicit false

namespace Astra.SumService316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local tap slot see wireAt runAt port meet lit read seen applyWire)

open Seeker.Repeat098 (repeatWord98 end98)

open Seeker.Domain089 (afterService89 serveThenSettle89)

open Seeker.Pair083 (named83)

open Seeker.Derivation (flatFinish)

open APFOne.OccupiedFlight (charge charge_append)

open APFSib.TwoSums

open Astra.SumKeeper316

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

def again (w : Local) (o : Bool) (n : ℕ) : Local :=
  (((made w o).append keeper).append (repeatWord98 n)).append (wireAt ask)

def final (s : Room) (o : Bool) (n : ℕ) := runAt ask (end98 (n+1) (sumRoom o s).2)

end Astra.SumService316
