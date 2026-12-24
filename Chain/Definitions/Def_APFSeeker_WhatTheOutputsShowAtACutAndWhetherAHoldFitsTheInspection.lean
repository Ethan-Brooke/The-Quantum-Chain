/-
name: APFSeeker_WhatTheOutputsShowAtACutAndWhetherAHoldFitsTheInspection
title: What the outputs show at a cut and whether a hold fits the inspection
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 363 (Closet seeker/363), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: view, fits. At one gate, on a cut and the cut half a turn on.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheOppositePreparationTheCommonHalfTurnAndTheInspection
import Definitions.Def_APFSeeker_TheOutputsOfAFixedRingAndAMovingOneAndTheTwoTurnsAsHolds
import Theorems.Thm_APFSeeker_From_two_paid_cuts_half_a_turn_apart_the_start_that_both_orders_share_and_then_one_fixed_inspection_leaves_nothing_by_which_any_later_word_could_tell_them
import Theorems.Thm_APFSeeker_Both_ends_are_holds_of_the_two_rings_outputs_that_go_with_the_common_knock_and_one_order_tried_on_two_opposite_starts_tells_as_much_as_both_orders_on_one

set_option autoImplicit false

namespace Order363

open CausalOrder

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

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open APFSib.MobiusOccupant.ContextHoldReach (Outs cknock)

open PhaseRetention (Motion uptake permits recoverable)

def view (s : Room) := output (bank s.2 0) (bank s.2 1)

def fits (s : Room) : Prop :=
  ∃ F : Outs 2 → Outs 2, Compatible F ∧
    F (view s) (1,false) = view (seenAt s) (1,false) ∧
    F (view (common s)) (1,false) = view (seenAt (common s)) (1,false)

open Seeker.Prediction312 (respects)

open Seeker.Derivation (sameWord flatFinish flatWrite flatCut)

end Order363
