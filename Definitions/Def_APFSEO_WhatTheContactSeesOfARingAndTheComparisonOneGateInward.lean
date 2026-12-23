/-
name: APFSEO_WhatTheContactSeesOfARingAndTheComparisonOneGateInward
title: What the contact sees of a ring and the comparison one gate inward
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When does one turn change another?" (Closet apf-seo/time-contact-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: visible, edge, inner. Gates three and seven, and gates two and six.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheContactOfTwoRingsThatAsksByDriveAndOutputsAndARingThatIsReadyForIt
import Theorems.Thm_APFSEO_If_a_contact_crosses_a_ring_only_when_that_ring_is_ready_then_a_ring_that_is_ready_sends_nothing_back_and_one_crossing_by_the_contact_takes_it_one_knock_on

set_option autoImplicit false

namespace ContactStudy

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

/-- All three values which 342 sees on one bank. -/
def visible (x : St) := (x.1,x.2 3,x.2 7)

def edge (z : St) (i : Fin 8) (k : ℕ) :=
  let a := pulse k z
  let b := pulse (k+1) z
  visible a = visible b ∧ pendingBit a = false ∧
  (a.2 i ≠ b.2 i) ∧ (∀ j, j ≠ i → a.2 j = b.2 j) ∧
  uptake a ∧ ¬recoverable (trigger a) ∧ receptive b

/-- A second comparison, one gate inward on each output branch. -/
def inner (x : St) : Bool := x.1 != (!(x.2 2 != x.2 6))

end ContactStudy
