/-
name: APFSEO_With_all_else_fixed_one_more_gate_change_on_the_first_ring_decides_whether_the_end_of_the_second_goes_by_the_order_of_its_own_changes
title: With all else fixed one more gate change on the first ring decides whether the end of the second goes by the order of its own changes
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "When does one turn change another?" (Closet apf-seo/time-contact-perturbations-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. directions, distinguish: two tables of four trials each.
 2. interference: one more change on either ring takes the difference away, and the two are told apart.
 3. supplied: on both original launches.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TwoTablesOfTrialsByHowFarEachRingHasGone
import Theorems.Thm_APFSEO_From_one_paid_cut_any_two_settled_states_are_prepared_each_ring_goes_part_of_a_turn_the_contact_is_put_and_the_end_is_asked_at_cell_seventeen_for_three_units_in_all
import Theorems.Thm_APFSEO_Whether_a_ring_is_ready_does_not_show_in_its_drive_and_two_outputs_but_it_shows_in_two_comparisons_the_outer_pair_of_gates_and_the_pair_one_gate_inward
import Definitions.Def_APFSEO_ATrialOfTheContactAfterSomeRoundsOnEachRingAndTheQuestionAtCellSeventeen
import Definitions.Def_APFSEO_WhatTheContactSeesOfARingAndTheComparisonOneGateInward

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

theorem directions (p : paid C hr x w s) (h : rings s = (z0,z0)) :
    corners C hr x w s := by
  intro b
  refine ⟨observe p 2 2 (by decide) (by decide) b _ _ h ?_ ?_ ?_,
    observe p 2 3 (by decide) (by decide) b _ _ h ?_ ?_ ?_,
    observe p 3 2 (by decide) (by decide) b _ _ h ?_ ?_ ?_,
    observe p 3 3 (by decide) (by decide) b _ _ h ?_ ?_ ?_⟩ <;>
    cases b <;> decide +kernel

theorem distinguish (p : paid C hr x w s) (h : rings s = (z2,z2)) :
    hiddenTest C hr x w s := by
  intro b
  refine ⟨observe p 1 2 (by decide) (by decide) b _ _ h ?_ ?_ ?_,
    observe p 1 3 (by decide) (by decide) b _ _ h ?_ ?_ ?_,
    observe p 2 2 (by decide) (by decide) b _ _ h ?_ ?_ ?_,
    observe p 2 3 (by decide) (by decide) b _ _ h ?_ ?_ ?_⟩ <;>
    cases b <;> decide +kernel

/-- Fix the second bank at change two. One further effective change on
    bank zero now switches off the cause of order sensitivity on bank one.
    Alternatively, one further change on bank one makes the request benign. -/
theorem interference (h : hiddenTest C hr x w s) :
    ¬ sees17 C x (trial 1 2 false w) ∧ sees17 C x (trial 1 2 true w) ∧
    (∀ b, ¬ sees17 C x (trial 1 3 b w)) ∧
    (∀ b, sees17 C x (trial 2 2 b w) ∧ sees17 C x (trial 2 3 b w)) := by
  exact ⟨fun e => (by decide : (z0.2 7) ≠ true) (((h false).1.2.2.1).mp e),
    (h true).1.2.2.1.mpr rfl,
    fun b e => (by decide : (z0.2 7) ≠ true) ((h b).2.1.2.2.1.mp e),
    fun b => ⟨(h b).2.2.1.2.2.1.mpr rfl,(h b).2.2.2.2.2.1.mpr rfl⟩⟩

theorem supplied (C : NNReal) (hc : 1 ≤ C) (d : Bool) :
    let y := start site d named83
    let r := afterService89 named83
    (∃ l, corners C (respects hc) y (serveThenSettle89.append (appendW l)) (actW r l)) ∧
    (∃ l, hiddenTest C (respects hc) y (serveThenSettle89.append (appendW l)) (actW r l)) := by
  have p := named_start C hc d
  obtain ⟨l,q,h⟩ := prepare p z0 z0 (by decide) (by decide)
  obtain ⟨m,u,v⟩ := prepare p z2 z2 (by decide) (by decide)
  exact ⟨⟨l,directions q h⟩,⟨m,distinguish u v⟩⟩

end ContactStudy
