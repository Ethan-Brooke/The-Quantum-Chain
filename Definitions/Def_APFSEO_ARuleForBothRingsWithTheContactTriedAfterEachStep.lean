/-
name: APFSEO_ARuleForBothRingsWithTheContactTriedAfterEachStep
title: A rule for both rings with the contact tried after each step
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Common rotation of the raw form" (Closet apf-seo/time-common-rotation-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: watched. On equal rings.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ARuleRunOnBothRingsAndWhatIsThenPaid
import Definitions.Def_APFSEO_TheRuleThatCrossesTheDriveTwiceMoreInEachTurn
import Definitions.Def_APFSEO_EightChangesFromTwoOppositeStarts
import Theorems.Thm_APFSEO_Any_rule_of_the_present_state_can_be_run_on_both_rings_of_the_paid_service_and_two_equal_rings_under_a_rule_that_treats_them_alike_stay_equal
import Theorems.Thm_APFSEO_Another_rule_of_the_present_state_makes_the_same_quarter_turn_in_seven_steps_crossing_the_drive_twice_more_on_the_way_with_the_same_gates_changed_in_the_same_order
import Theorems.Thm_APFSEO_Two_settled_rings_have_the_same_drive_exactly_when_they_are_alike_or_half_a_turn_apart_so_a_common_drive_does_not_show_a_common_start

set_option autoImplicit false

namespace RawOrbit

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

open CausalOrder

open LawsOfForm APFPaper1.Continuation

open APFOne hiding St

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

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

open Seeker.Prediction312 (respects)

open Seeker.Families090 (cellTest90 cellTestKeys90 cellTestRuns90)

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

open Balance365 (Policy control Future pair profile_iff universal)

open ContactStudy (checkedRoute)

open SharedOrigin (diagonal silent)

/-- On equal inputs, the protected contact is sampled after every update.
    Even sampling on the extra crossings leaves both traces in place. -/
def watched (f : St → St) : Policy := fun u => checkedRoute (together f u)

end RawOrbit
