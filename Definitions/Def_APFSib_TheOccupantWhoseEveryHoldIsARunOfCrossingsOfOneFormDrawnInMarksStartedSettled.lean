/-
name: APFSib_TheOccupantWhoseEveryHoldIsARunOfCrossingsOfOneFormDrawnInMarksStartedSettled
title: The occupant whose every hold is a run of crossings of one form drawn in marks started settled
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: byCrossings. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_K1_to_K5_and_the_closing_theorem_hold_on_the_occupant_whose_rings_are_Spencer_Browns_modulators_started_settled_side_by_side
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.Perm.Fin
import Definitions.Def_APFSib_WhatADrawnFormReadsAndTheRingMovesARunOfCrossingsMakesOnItWithTheTwoMovers
import Definitions.Def_APFSib_RingsAndMoversDrawnInMarksWithTheLinesThatAreCrossedAndTheStagesOfACrossing
import Theorems.Thm_APFSib_On_the_form_drawn_in_marks_the_runs_of_crossings_do_to_the_outputs_just_what_record_193_says_holds_do_and_two_movers_reach_every_exchange_of_rings
import Theorems.Thm_APFSib_In_a_form_of_rings_and_movers_drawn_in_marks_each_crossing_settles_again_and_it_knocks_one_ring_or_moves_the_rings_as_its_mover_says_and_nothing_else

set_option autoImplicit false

namespace APFSib.TheMoverDrawn

open APFSib.MobiusOccupant.ContextHoldReach (Outs mono cknock)

open APFSib.HeldRingWorld (Hold)

open APFBuilder.OccupantRebuilt (Made)

variable {N m : ℕ} (τ : Fin m → Equiv.Perm (Fin N))

variable (gen : Subgroup.closure (Set.range τ) = ⊤)

/-- **Held rings whose every hold is a run of crossings** of one form drawn in marks, started settled. -/
noncomputable def byCrossings : Made where
  X g := {x : Form (g + 1) 2 // Settled (twoMovers g) x}
  outs _ x := reads x.1
  act g h x := ⟨run (twoMovers g) (every_hold_is_a_run_of_crossings (twoMovers g) (two_movers_reach_every_exchange g) h).choose x.1, a_run_leaves_it_settled _ _ x.2⟩
  acts g h x := (every_hold_is_a_run_of_crossings (twoMovers g) (two_movers_reach_every_exchange g) h).choose_spec x.1 x.2
  every g o := ⟨⟨rest (twoMovers g) fun r => (o (r, false), o (r, true)), a_rest_is_settled _ _⟩, by
    show reads (rest _ _) = o
    rw [reads_rest]; funext ⟨r, b⟩; cases b <;> simp [asOuts]⟩

open APFBuilder.AnyRule APFSib.K1Experiments APFSib.OnMarks

variable [ru : AfterARecord] (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

end APFSib.TheMoverDrawn
