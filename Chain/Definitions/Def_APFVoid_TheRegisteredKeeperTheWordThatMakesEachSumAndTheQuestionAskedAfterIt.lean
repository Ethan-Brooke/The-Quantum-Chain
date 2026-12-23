/-
name: APFVoid_TheRegisteredKeeperTheWordThatMakesEachSumAndTheQuestionAskedAfterIt
title: The registered keeper, the word that makes each sum, and the question asked after it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original keeper requires of the two reference sums, Closet 3c1fa86c9, void/reference-duty-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. keeper: the registered keeper of the service. made: the word that forms either sum.
 2. question: Sib's all-live question with its answer read. booked: the original book is present.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_all_original_fragments_preserve_agreement_including_their_execution_domains
import Theorems.Thm_APFVoid_on_the_room_reached_from_the_original_launch_the_pair_of_labels_and_the_two_sums_with_a_kept_reference_are_two_tests_each_run_and_paid

set_option autoImplicit false

namespace Astra.SumKeeper316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233

open Seeker.Meet317 (Local Lead runAt wireAt applyWire attach weaken meet lit read seen)

open Seeker.Domain089 (serveThenSettle89 afterService89)

open Seeker.Derivation (flatFinish)

open Seeker.Pair083 (named83)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge)

open APFSib.TwoSums

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

def keeper : Local := (pKeepTwo site).val.2

def made (v : Local) (o : Bool) := (v.append (wireAt (forkTwo o))).append (wireAt meet)

def question (d : Bool) : Local := (wireAt ask).append (read d)

def booked (s : Room) := s.1.1 (TurnWriter.pairKey site) = true

end Astra.SumKeeper316
