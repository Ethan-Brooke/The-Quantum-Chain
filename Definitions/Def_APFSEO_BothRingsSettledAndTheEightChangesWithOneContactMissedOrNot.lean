/-
name: APFSEO_BothRingsSettledAndTheEightChangesWithOneContactMissedOrNot
title: Both rings settled and the eight changes with one contact missed or not
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "One check apart" (Closet apf-seo/time-selection-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: jointRest, seen, test8. And what the four outputs show.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WhatIsReachedOnTheServiceByARunAndTwoRunsWithOneBeginning
import Definitions.Def_APFSEO_TwoRingsEqualAfterThreeChangesEachAndWhatCanComeNext
import Theorems.Thm_APFSEO_On_the_paid_service_two_runs_that_share_their_first_six_changes_settle_in_different_ends_by_which_ring_made_the_seventh_and_other_runs_never_settle_however_long_they_are
import Theorems.Thm_APFSEO_Where_two_rings_are_equal_no_rule_that_goes_by_the_pair_alone_and_treats_the_rings_alike_can_pick_one_of_them_to_change_and_the_only_such_change_is_both_at_once

set_option autoImplicit false

namespace SerialContact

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

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open Seeker.Prediction312 (respects)

open ContactStudy (Rings pendingBit allow checkedRoute trigger relay receptive reached)

open ContactStudy (rings)

def jointRest (u : Rings) := held u.1 ∧ held u.2

def seen (u : Rings) := ((u.1.2 3,u.1.2 7),(u.2.2 3,u.2.2 7))

def test8 (late : Bool) : List Click := initialSix ++ [(0,7,late),(1,7,false)]

end SerialContact
