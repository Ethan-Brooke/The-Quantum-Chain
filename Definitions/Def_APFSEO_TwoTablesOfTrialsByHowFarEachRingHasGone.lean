/-
name: APFSEO_TwoTablesOfTrialsByHowFarEachRingHasGone
title: Two tables of trials by how far each ring has gone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When does one turn change another?" (Closet apf-seo/time-contact-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: corners, hiddenTest. With what comes out by each order.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_ATrialOfTheContactAfterSomeRoundsOnEachRingAndTheQuestionAtCellSeventeen
import Definitions.Def_APFSEO_WhatTheContactSeesOfARingAndTheComparisonOneGateInward
import Theorems.Thm_APFSEO_From_one_paid_cut_any_two_settled_states_are_prepared_each_ring_goes_part_of_a_turn_the_contact_is_put_and_the_end_is_asked_at_cell_seventeen_for_three_units_in_all
import Theorems.Thm_APFSEO_Whether_a_ring_is_ready_does_not_show_in_its_drive_and_two_outputs_but_it_shows_in_two_comparisons_the_outer_pair_of_gates_and_the_pair_one_gate_inward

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

def corners (C : NNReal) (hr : Respects C) (x : Room) (w : Local) (s : Room) :=
  ∀ b : Bool,
    receipt C hr x w s 2 2 b (z2, if b then z2 else z0) ∧
    receipt C hr x w s 2 3 b (z1,z2) ∧
    receipt C hr x w s 3 2 b (z2,z1) ∧
    receipt C hr x w s 3 3 b (z1,z1)

def hiddenTest (C : NNReal) (hr : Respects C) (x : Room) (w : Local) (s : Room) :=
  ∀ b : Bool,
    receipt C hr x w s 1 2 b (z3, if b then z2 else z0) ∧
    receipt C hr x w s 1 3 b (z3,z0) ∧
    receipt C hr x w s 2 2 b (z3,z3) ∧
    receipt C hr x w s 2 3 b (z3,z3)

end ContactStudy
