/-
name: APFSeeker_S343_TheUpdatesARingNeedsBetweenTwoSettledAnswers_part_2
title: The updates a ring needs between two settled answers, part 2
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Seeker; trial 343 of the packet 350 to 353 (251 sources), Closet seeker/343/README.md, December 2026; research, carried by the builder
 under record 196 on the author's word of 22 December, 08:14 Pacific: "Proceed with seekers stuff".
status: research
statement: in words.
 The definitions of trial 343 that need its first theorems, each under the author's own name and, where there is one, the author's own comment:
    DriveCount343.pulse, DriveCount343.compare.
 Sources, in order: DriveCount343.
note: The original two-ring occupant and its alignment are used throughout. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_an_answer_of_two_held_rings_that_settles_by_five_updates_and_loses_one_distinction_has_just_the_product_classes_and_six_updates_allow_the_reflected_part_1
import Definitions.Def_APFSeeker_S342_TheContactThatPassesAWaitingChangeToTheOtherDrive
import Definitions.Def_APFSeeker_S319_TheWiresThatWriteTheProductOrTheConjugateBeforeTheCopyAndTheRenewedService
import Definitions.Def_APFSeeker_S330_TheVisibleSignsOfARingOnTheWayToItsNextRest_part_1
import Theorems.Thm_APFOccupant_the_raw_joint_of_two_ways_folds_onto_the_paper_6_joint_the_raw_pair_to_the_pair_both_knocks_to_its_quarter_turn_the_factor_of_two_kept_and_sibs_steps_on_it
import Theorems.Thm_APFPaper5_K1_the_two_ends_of_a_mark_make_the_wave_and_the_modulator_turns_a_quarter_for_each_crossing_of_its_input
import Theorems.Thm_APFSeeker_a_detectable_simultaneous_turn_and_any_loss_force_both_the_product_and_the_shared_turn
import Theorems.Thm_APFSeeker_a_loss_and_two_surviving_distinctions_force_the_product_even_for_arbitrary_answers
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Theorems.Thm_APFSeeker_the_eight_paid_histories_obey_the_knock_condition_for_every_choice_of_the_last_wire

set_option autoImplicit false

namespace Seeker.Actual335
end Seeker.Actual335
namespace Astra.Apparatus316
end Astra.Apparatus316
namespace Astra.RecordRefinement316
end Astra.RecordRefinement316
namespace Seeker.Clock341
end Seeker.Clock341
namespace Seeker.Clock343
end Seeker.Clock343
namespace Seeker.Contact326
end Seeker.Contact326
namespace Seeker.Cycle326
end Seeker.Cycle326
namespace Seeker.Flag321
end Seeker.Flag321
namespace Seeker.Moments340
end Seeker.Moments340
namespace Seeker.Motion330
end Seeker.Motion330
namespace Seeker.Moves339
end Seeker.Moves339
namespace Seeker.Pair339
end Seeker.Pair339
namespace Seeker.Cancel321
end Seeker.Cancel321
namespace Seeker.Duty321
end Seeker.Duty321
namespace Seeker.Effects321
end Seeker.Effects321
namespace Seeker.Other319
end Seeker.Other319
namespace Seeker.Pack320
end Seeker.Pack320
namespace Seeker.Serial319
end Seeker.Serial319
namespace Seeker.Trial320
end Seeker.Trial320
namespace Seeker.Sharp343
end Seeker.Sharp343
namespace Seeker.Spread340
end Seeker.Spread340
namespace Seeker.Train342
end Seeker.Train342
namespace Seeker.Whole335
end Seeker.Whole335

namespace Seeker.DriveCount343
open Seeker.Cancel321
open Seeker.Effects321 Seeker.Duty321
open Seeker.Trial320
open Seeker.Other319 (mirror lead)
open Seeker.Serial319 (fine doubleRoom doubleWord)
open Seeker.Pack320 Seeker.Meet317
open Seeker.Close318
open APFOne APFPaper1.Continuation
open Seeker.Dispatch (Room)
open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132
open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316
open Seeker.Reuse116 (remaining)
open Seeker.Families090 (cellTest90)
open Astra.RecordRefinement316 Astra.Apparatus316
open APFSib.JointSheets
open Seeker.Frame194 (swapCtx exchangeRoom)
variable {t : Room} {v : Offer}
variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)
variable {y : Room}
open Cycle326 Contact326 Whole335 Actual335
open Pair339 Moves339 Flag321
open Moments340 Spread340 Clock341
open APFPaper5.K1
open Train342 (room)
open Motion330 (seen Raw)
open Sharp343 (forcedAt)
open Clock343 (fit)

def pulse := [true,false,false,false]

/-- Both executed tests start after the first real contact. Their
    input traces differ but their paid futures match the second contact. -/
def compare (C : NNReal) (hr : Respects C) (x : Room) (w : Offer) (s : Room) : Prop :=
  let y := room s [true]
  let v := Train342.word w [true]
  let z := room s [true,false]
  let j := Train342.word w [true,false]
  paid C hr x v y ∧ paid C hr x j z ∧
  (∀ k, count (context89 y.2 k) pulse = 1 ∧ count (context89 y.2 k) noisy = 3) ∧
  ∀ u, u = pulse ∨ u = noisy →
    paid C hr x (v.append (Drives343.send u u)) (Drives343.finish y u u) ∧
    remaining C x (v.append (Drives343.send u u)) = remaining C x j

end Seeker.DriveCount343
