/-
name: APFSib_TheFormDrawnInMarksAsAContext
title: The form drawn in marks as a context
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: drawn. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AContextWithStatesRingsThatAreReadAndStepsAndItsHoldsAndWhenItIsOnePieceAndReached
import Definitions.Def_APFSib_TwoMembersOfAnyOneContextTogetherWithItsOwnHolds
import Definitions.Def_APFSib_WhatADrawnFormReadsAndTheRingMovesARunOfCrossingsMakesOnItWithTheTwoMovers
import Definitions.Def_APFSib_TheOccupantWhoseEveryHoldIsARunOfCrossingsOfOneFormDrawnInMarksStartedSettled
import Theorems.Thm_APFSib_On_any_context_whatever_it_is_made_of_the_ends_hold_with_its_own_holds_exactly_when_it_is_one_piece_and_every_reading_can_be_reached
import Theorems.Thm_APFSib_In_any_context_that_is_one_piece_and_reached_its_two_members_compose_as_the_tree_has_it_with_the_holds_of_the_context_alone
import Theorems.Thm_APFSib_On_the_form_drawn_in_marks_the_runs_of_crossings_do_to_the_outputs_just_what_record_193_says_holds_do_and_two_movers_reach_every_exchange_of_rings
import Theorems.Thm_APFSib_K1_to_K5_and_the_closing_theorem_hold_on_the_occupant_whose_rings_and_movers_are_both_drawn_in_marks_and_whose_every_hold_is_a_run_of_crossings

set_option autoImplicit false

namespace APFSib.EveryContext

open APFSib.TheMoverDrawn APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFOccupant.RingWords APFOccupant.RingWordsSpread APFSib.K1Experiments Matrix

open APFSib.K2OnTheOccupant (holdsOf a_run_does_what_its_matrix_does)

variable {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N))

/-- the drawn form as a context: its settled states, its listed outputs, and its steps, each a crossing of its lines -/
def drawn : Context N where
  X := {x : Form N m // Settled τ x}
  reads x := TheMoverDrawn.reads x.1
  every o := ⟨⟨rest τ fun r => (o (r, false), o (r, true)), a_rest_is_settled _ _⟩, by
    show TheMoverDrawn.reads (rest _ _) = o
    rw [reads_rest]; funext ⟨r, b⟩; cases b <;> simp [asOuts]⟩
  Step := Name N m
  does ℓ x := ⟨step τ ℓ x.1, a_run_leaves_it_settled τ [ℓ] x.2⟩

end APFSib.EveryContext
