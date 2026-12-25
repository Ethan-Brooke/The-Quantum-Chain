/-
name: APFSib_In_any_context_that_is_one_piece_and_reached_its_two_members_compose_as_the_tree_has_it_with_the_holds_of_the_context_alone
title: In any context that is one piece and reached its two members compose as the tree has it with the holds of the context alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The two members, with the holds of the context as in the slice before.
 Proved here: the_two_members_compose_in_any_context.
note: Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TwoMembersOfAnyOneContextTogetherWithItsOwnHolds
import Theorems.Thm_APFSib_On_any_context_whatever_it_is_made_of_the_ends_hold_with_its_own_holds_exactly_when_it_is_one_piece_and_every_reading_can_be_reached
import Theorems.Thm_APFSib_The_results_on_held_rings_need_no_two_rings_swapped_alone_but_only_that_no_ring_is_stuck_and_at_two_rings_that_asks_for_the_swap_itself
import Theorems.Thm_APFSib_The_two_members_of_one_context_compose_as_the_tree_has_it_with_allowed_runs_alone_when_no_ring_of_either_is_stuck
import Definitions.Def_APFSib_AContextWithStatesRingsThatAreReadAndStepsAndItsHoldsAndWhenItIsOnePieceAndReached
import Definitions.Def_APFSib_RunsWhoseExchangesAreInAGivenGroupOfRingMovesAndWhatItIsThatNoRingIsStuck
import Definitions.Def_APFSib_TwoMembersOfOneContextTogetherWithAllowedRunsAlone

set_option autoImplicit false

namespace APFSib.EveryContext

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K3OnTheOccupant hiding IsLoop loop_iff

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled

open APFBuilder.AddedUp

open APFSib.FewerMoves (run_form near_eq runNum_app runNum_flat whole_number_matrices)

open scoped ComplexOrder

variable {n : ℕ}

variable (F : Context n)

variable {A : Set (List (RMove n))} {k : ℕ}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

/-- **Item (v) with each member's own holds.** -/
theorem the_two_members_compose_in_any_context (eps : ℝ) (heps : 0 < eps) (T : ∀ g : ℕ, Outs g → List (Hold g)) (hT : ∀ g o, Tests (T g o) o) {m : ℕ} {A : Set (List (RMove m))}
    {B : Set (List (RMove n))} {C : Set (List (RMove (m * n)))} (b : Beside A B C) : ∃ R : APFTarget.CompositeRep (togetherA eps heps T hT b), APFTarget.KTensor R :=
  ⟨{ RA := soundA A eps heps (T m) (hT m), RB := soundA B eps heps (T n) (hT n), RAB := soundA C eps heps (T (m * n)) (hT (m * n)),
     V := frame m n, isometry := frame_facts.1,
     product_effects := fun q q' => (backOf_both q.1.N q.1.L q'.1.N q'.1.L q.1.E q'.1.E).trans (frame_facts.2.2 _ _) }, frame_facts.2.1⟩

end APFSib.EveryContext
