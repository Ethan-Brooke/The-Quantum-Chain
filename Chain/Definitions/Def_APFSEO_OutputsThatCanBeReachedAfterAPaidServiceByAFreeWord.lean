/-
name: APFSEO_OutputsThatCanBeReachedAfterAPaidServiceByAFreeWord
title: Outputs that can be reached after a paid service by a free word
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Which relation does the original service protect?" (Closet apf-seo/mobius-served-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: destination. On the original serving trial.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFMark_TheSourceDataOfTheWorldOfMarksInWordForm
import Theorems.Thm_APFSeeker_each_step_of_the_mark_meeting_preserves_the_carried_task_and_the_complete_three_key_bill
import Theorems.Thm_APFSeeker_one_full_B06_service_yields_the_certain_control_and_an_exact_boundary_on_the_later_reading
import Definitions.Def_APFSEO_AQuestionOfOneRingsOutputsAndAQuestionOfTwoDrives
import Theorems.Thm_APFSEO_Of_one_ring_alone_no_question_but_a_constant_is_kept_through_its_own_turns_and_of_the_two_drives_alone_every_kept_question_is_whether_they_agree

set_option autoImplicit false

namespace ServedStudy

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy

open Seeker.Prediction312 (respects)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

def destination (C : NNReal) (hr : Respects C) (x s : Room) (w : Local) (o : PairState) : Prop :=
  ∃ (v : Local) (u : Room), Executes step v s u ∧ charge v = ∅ ∧
    paid C hr x (w.append v) u ∧ raw u.2 = o

end ServedStudy
