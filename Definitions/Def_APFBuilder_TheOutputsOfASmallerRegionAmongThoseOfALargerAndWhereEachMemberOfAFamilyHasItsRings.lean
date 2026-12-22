/-
name: APFBuilder_TheOutputsOfASmallerRegionAmongThoseOfALargerAndWhereEachMemberOfAFamilyHasItsRings
title: The outputs of a smaller region among those of a larger, and where each member of a family has its rings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Regions623, 22 December 2026, on the Auditor's message 287 to this seat; research, carried under record 196.
 Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 1. inLarger: an output of the smaller region, named among those of the larger. The new rings come first.
 2. ringsOf: where each member of a family of k has its n rings.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheEffectiveGroupOfOneRingAndOfOneRingTurnedAloneAsTheRotationsOfARealPair
import Definitions.Def_APFSib_TheTurnASettledFamilyGivesOneRingAndTheSettledFamiliesAsTheUnitaryGroupOfTheRings
import Definitions.Def_APFSib_TheSettledFamiliesWhoseLoopsTurnOneRingAndLeaveTheOthers
import Definitions.Def_APFSib_TheGroupOfSettledFamiliesWhereTheySettleThoseThatKeepOneRingThoseThatTurnOneRingAloneAndRingZeroTurnedWithTheRest
import Definitions.Def_APFSib_TheTableOfATurnsCompletedScoresAFamilyOfLoopsThatSettlesAndReadingsHeldSideBySide
import Definitions.Def_APFSib_TheTurnWhoseHalfHasAGivenSlopeAndTheMovesOfAContextCanBeListed
import Theorems.Thm_APFSib_K3_with_the_circle_exact_on_the_rebuilt_occupant_the_settled_families_of_loops_of_one_ring_are_SO2_and_the_other_clauses_together
import Theorems.Thm_APFSib_every_turn_of_one_ring_is_where_some_family_settles_and_for_one_ring_turned_alone_what_counts_as_nothing_is_what_no_completed_score_sees
import Theorems.Thm_APFSib_with_ring_0_turned_by_one_turn_and_the_rings_read_by_another_no_completed_score_sees_it_exactly_when_the_two_turns_are_one
import Theorems.Thm_APFSib_the_settled_families_are_told_apart_by_where_their_completed_scores_settle_and_every_unitary_turn_is_one
import Theorems.Thm_APFSib_turns_of_one_ring_that_leave_the_others_compose_and_are_undone_by_the_same_ring_turned_back
import Theorems.Thm_APFSib_a_loop_is_one_closed_run_of_a_context_with_rings_for_each_member_and_that_run_walked_back_is_the_loop_walked_back
import Theorems.Thm_APFSib_a_family_of_loops_settles_in_every_completed_score_exactly_when_what_it_does_settles_and_then_at_a_unitary_turn
import Theorems.Thm_APFSib_a_family_of_at_most_two_N_squared_runs_comes_as_near_as_two_over_N_to_every_turn_and_no_family_of_M_runs_turns_a_ring_by_less_than_the_root_of_two_over_M
import Theorems.Thm_APFBuilder_K3s_loops_are_made_of_full_runs_from_the_seat_on_the_same_rings_each_at_no_more_than_the_whole_bill_and_so_is_the_later_test_that_sees_a_turn
import Theorems.Thm_APFAuditor_with_the_holds_of_a_test_fixed_before_the_preparation_one_greatest_draw_is_admitted_and_its_bill_is_the_score_less_half_of_the_whole

set_option autoImplicit false

namespace APFBuilder.Regions623

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant

variable {n : ℕ}

/-- An output of the smaller region, named among the outputs of the larger. The new rings come first. -/
def inLarger (b : ℕ) {a : ℕ} : Rd a ↪ Rd (b + a) :=
  ⟨fun i => (Fin.natAdd b i.1, i.2), fun i j h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext ((Fin.natAdd_injective a b) h.1) h.2⟩

/-- Where each member of a family has its rings. -/
def ringsOf (n : ℕ) : (k : ℕ) → Fin k → Fin n → Fin (rings n k)
  | 0 => fun i => i.elim0
  | k + 1 => Fin.cons (fun r => Fin.castAdd (rings n k) r) fun i r => Fin.natAdd n (ringsOf n k i r)

variable (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g)

end APFBuilder.Regions623
