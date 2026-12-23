/-
name: APFAuditor_a_settled_turn_of_K3_acts_by_a_conjugation_that_is_positive_beside_every_reference_keeps_every_trace_and_leaves_the_reference_as_it_was
title: A settled turn of K3 acts by a conjugation that is positive beside every reference, keeps every trace, and leaves the reference as it was
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 291, Closet 20514f860, auditor/291/check, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 completed: let a family of loops settle, as in record 256, at a turn. The conjugation by that turn is completely positive, keeps every trace, and leaves every
 question of a reference of any size reading as before.
note: At the completed level only. No finite run is claimed for an arbitrary settled turn. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Theorems.Thm_APFSib_K3_with_the_circle_exact_on_the_rebuilt_occupant_the_settled_families_of_loops_of_one_ring_are_SO2_and_the_other_clauses_together
import Theorems.Thm_APFSib_every_turn_of_one_ring_is_where_some_family_settles_and_for_one_ring_turned_alone_what_counts_as_nothing_is_what_no_completed_score_sees
import Theorems.Thm_APFSib_with_ring_0_turned_by_one_turn_and_the_rings_read_by_another_no_completed_score_sees_it_exactly_when_the_two_turns_are_one
import Theorems.Thm_APFSib_the_settled_families_are_told_apart_by_where_their_completed_scores_settle_and_every_unitary_turn_is_one
import Theorems.Thm_APFSib_turns_of_one_ring_that_leave_the_others_compose_and_are_undone_by_the_same_ring_turned_back
import Theorems.Thm_APFSib_a_loop_is_one_closed_run_of_a_context_with_rings_for_each_member_and_that_run_walked_back_is_the_loop_walked_back
import Theorems.Thm_APFSib_a_family_of_loops_settles_in_every_completed_score_exactly_when_what_it_does_settles_and_then_at_a_unitary_turn
import Theorems.Thm_APFSib_a_family_of_at_most_two_N_squared_runs_comes_as_near_as_two_over_N_to_every_turn_and_no_family_of_M_runs_turns_a_ring_by_less_than_the_root_of_two_over_M
import Theorems.Thm_APFSib_K5_on_the_rebuilt_occupant_its_four_clauses_together_for_every_event_of_the_fragment_on_a_member_beside_a_reference_of_the_occupants_own_rings
import Definitions.Def_APFSib_TheEffectiveGroupOfOneRingAndOfOneRingTurnedAloneAsTheRotationsOfARealPair
import Definitions.Def_APFSib_TheTurnASettledFamilyGivesOneRingAndTheSettledFamiliesAsTheUnitaryGroupOfTheRings
import Definitions.Def_APFSib_TheSettledFamiliesWhoseLoopsTurnOneRingAndLeaveTheOthers
import Definitions.Def_APFSib_TheGroupOfSettledFamiliesWhereTheySettleThoseThatKeepOneRingThoseThatTurnOneRingAloneAndRingZeroTurnedWithTheRest
import Definitions.Def_APFSib_TheTableOfATurnsCompletedScoresAFamilyOfLoopsThatSettlesAndReadingsHeldSideBySide
import Definitions.Def_APFSib_TheTurnWhoseHalfHasAGivenSlopeAndTheMovesOfAContextCanBeListed
import Definitions.Def_APFSib_OneEventAfterAnother

set_option autoImplicit false

namespace APFAuditor.Settled291

open APFSib.K3OnTheOccupant APFSib.K5OnTheOccupant APFSib.K4OnTheOccupant Matrix

open scoped ComplexOrder

theorem completed {n : ℕ} (s : Settled n) :
    let Un : Matrix (Fin n) (Fin n) ℂ := settledAt n s
    CompletelyPositive (conjBy Un) ∧
    (∀ Z, (conjBy Un Z).trace = Z.trace) ∧
    ∀ k, ∀ Z X, (withReference k (conjBy Un) Z * inFirst n X).trace =
      (Z * inFirst n X).trace := by
  intro Un
  have unit : Unᴴ * Un = 1 := mem_unitaryGroup_iff'.1 (settledAt n s).2
  have tr : ∀ Z, (conjBy Un Z).trace = Z.trace := by
    intro Z
    rw [conjBy_apply, trace_mul_comm, ← mul_assoc, unit, one_mul]
  refine ⟨a_sum_of_conjugations_is_completely_positive _ ?_, tr,
    fun _ Z X => the_reference_is_left_as_it_was _ tr Z X⟩
  exact ⟨1, fun _ => Un, by simp⟩

end APFAuditor.Settled291
