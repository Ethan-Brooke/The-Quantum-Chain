/-
name: APFSEO_ARuleForTwoRingsThatTreatsThemAlikeAndAlwaysChangesSomething
title: A rule for two rings that treats them alike and always changes something
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can two interacting rings remember a common origin?" (Closet apf-seo/time-shared-origin-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: nextBatch, diagonal, neutral, responsive, full, episode, wait7, now7. And two lists that differ in one missed contact.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_WhatARunOnTheServiceLeavesAndWhatItCosts
import Definitions.Def_APFSEO_HowManyQuarterTurnsOneRingIsAheadOfTheOther
import Theorems.Thm_APFSEO_On_the_paid_service_rings_prepared_alike_settle_alike_if_they_keep_to_one_change_may_run_on_if_two_are_allowed_and_may_come_apart_if_four_are_each_for_three_units
import Theorems.Thm_APFSEO_While_two_rings_numbers_of_changes_differ_by_three_at_most_they_settle_as_far_apart_as_they_started_and_with_no_such_bound_one_end_is_reached_from_every_pair_of_starts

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

/-- A nonempty simultaneous choice of enabled changes, followed by
    one sample of the phase-protecting contact. -/
def nextBatch (a b : Rings) :=
  ∃ g h : Gates, LocalUpdate a.1.1 a.1.2 g ∧ LocalUpdate a.2.1 a.2.2 h ∧
    (g ≠ a.1.2 ∨ h ≠ a.2.2) ∧
    b = checkedRoute ((a.1.1,g),(a.2.1,h))

def diagonal (a : St) : Rings := (a,a)

def neutral (F : Rings → Rings) := ∀ u, F u.swap = (F u).swap

def responsive (F : Rings → Rings) :=
  ∀ a, held a → ∀ k : ℕ, k < 4 →
    nextBatch (diagonal (pulse k a)) (F (diagonal (pulse k a)))

def full (u : Rings) := checkedRoute (CompletionStudy.refresh u.1,CompletionStudy.refresh u.2)

def episode (F : Rings → Rings) (u : Rings) := F^[4] (fire u)

/-- A single delayed check on paired counts distinguishes timing
    from start. Both branches are implementations on the paid service. -/
def wait7 : List Click :=
  [(0,0,false),(1,0,false),(0,1,false),(1,1,false),(0,6,false),(1,6,false),
   (0,7,true),(1,7,false)]

def now7 : List Click :=
  [(0,0,false),(1,0,false),(0,1,false),(1,1,false),(0,6,false),(1,6,false),
   (0,7,false),(1,7,false)]

end SharedOrigin
