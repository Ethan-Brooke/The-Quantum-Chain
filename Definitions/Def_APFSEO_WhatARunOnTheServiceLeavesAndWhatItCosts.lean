/-
name: APFSEO_WhatARunOnTheServiceLeavesAndWhatItCosts
title: What a run on the service leaves and what it costs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two interacting rings remember a common origin?" (Closet apf-seo/time-shared-origin-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: receipt. With the question at cell seventeen.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_RunsWithABoundOnTheLeadAndFourThatLeadToOneCommonState
import Definitions.Def_APFSEO_TheCommonEndOfTwoRingsByTheirCommonStart
import Theorems.Thm_APFSEO_If_one_ring_may_be_two_changes_ahead_two_rings_that_started_alike_can_run_on_for_ever_and_if_four_they_can_settle_a_quarter_turn_apart
import Theorems.Thm_APFSEO_Two_rings_that_started_alike_settle_alike_exactly_when_their_numbers_of_changes_agree_in_sixteens_and_the_end_alone_does_not_tell_the_start_but_the_end_with_the_number_does

set_option autoImplicit false

namespace SharedOrigin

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

open SerialContact (Click fire run valid advance moves misses path countA countB jointRest)

open ContactStudy (rings)

open SerialContact (trial settled)

open ContactStudy (sees17 test17 reading17)

def receipt (C : NNReal) (hr : Respects C) (x : Room) (w : Local) (s : Room)
    (l : List Click) (y z : St) :=
  let t := trial w s l
  paid C hr x t.1 t.2 ∧ rings t.2 = (y,z) ∧ charge t.1 = keys ∧
  (∀ ε, bill86 ε t.1 = 3*ε) ∧ (sees17 C x t.1 ↔ z.2 7 = true) ∧
  ∀ ε, bill86 ε (t.1.append test17) = 3*ε

end SharedOrigin
