/-
name: APFSib_any_loops_are_one_context_made_finer_and_every_turn_of_a_ring_is_had_by_one_context_made_finer_whose_loops_turn_that_ring_alone
title: Any loops are one context made finer, and every turn of a ring is had by one context made finer whose loops turn that ring alone
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, one context made finer, Closet 41e7d450f, 22 December 2026, on the author's "Yes" to him of 11:51, to proving the copying step;
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. any_loops_are_one_context_made_finer.
 2. every_turn_of_a_ring_is_had_by_one_context_made_finer: for every turn of a ring there are loops, each turning that ring and leaving the others, that
    are one context made finer and settle at that turn. They are among the families whose group is SO(2).
note: Offered to the Auditor on the one question that 287 leaves open for K3. The author's ruling of 18 November, 15:39 HST, names one context made finer as the
 special case of a single circle. No context of the tower holds the limit. K3 is not marked discharged by this row. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatItIsForLoopsTakenOneAfterAnotherToBeOneContextMadeFiner
import Theorems.Thm_APFSib_each_context_of_the_tower_is_the_nexts_first_rings_each_loop_keeps_its_turn_and_a_free_run_leads_from_any_loop_to_any_other
import Theorems.Thm_APFSib_a_copied_loop_turns_the_same_and_each_context_of_the_tower_has_room_for_whole_copies_of_every_loop_met_so_far
import Theorems.Thm_APFSib_a_wider_context_holds_a_narrower_one_the_same_words_can_follow_with_the_same_records_and_bills_and_carried_twice_is_carried_once
import Theorems.Thm_APFSib_K3_with_the_circle_exact_on_the_rebuilt_occupant_the_settled_families_of_loops_of_one_ring_are_SO2_and_the_other_clauses_together
import Theorems.Thm_APFSib_every_turn_of_one_ring_is_where_some_family_settles_and_for_one_ring_turned_alone_what_counts_as_nothing_is_what_no_completed_score_sees
import Theorems.Thm_APFSib_with_ring_0_turned_by_one_turn_and_the_rings_read_by_another_no_completed_score_sees_it_exactly_when_the_two_turns_are_one
import Theorems.Thm_APFSib_the_settled_families_are_told_apart_by_where_their_completed_scores_settle_and_every_unitary_turn_is_one
import Theorems.Thm_APFSib_turns_of_one_ring_that_leave_the_others_compose_and_are_undone_by_the_same_ring_turned_back
import Theorems.Thm_APFSib_a_loop_is_one_closed_run_of_a_context_with_rings_for_each_member_and_that_run_walked_back_is_the_loop_walked_back
import Theorems.Thm_APFSib_a_family_of_loops_settles_in_every_completed_score_exactly_when_what_it_does_settles_and_then_at_a_unitary_turn
import Theorems.Thm_APFSib_a_family_of_at_most_two_N_squared_runs_comes_as_near_as_two_over_N_to_every_turn_and_no_family_of_M_runs_turns_a_ring_by_less_than_the_root_of_two_over_M
import Definitions.Def_APFSib_TheEffectiveGroupOfOneRingAndOfOneRingTurnedAloneAsTheRotationsOfARealPair
import Definitions.Def_APFSib_TheTurnASettledFamilyGivesOneRingAndTheSettledFamiliesAsTheUnitaryGroupOfTheRings
import Definitions.Def_APFSib_TheSettledFamiliesWhoseLoopsTurnOneRingAndLeaveTheOthers
import Definitions.Def_APFSib_TheGroupOfSettledFamiliesWhereTheySettleThoseThatKeepOneRingThoseThatTurnOneRingAloneAndRingZeroTurnedWithTheRest
import Definitions.Def_APFSib_TheTableOfATurnsCompletedScoresAFamilyOfLoopsThatSettlesAndReadingsHeldSideBySide
import Definitions.Def_APFSib_TheTurnWhoseHalfHasAGivenSlopeAndTheMovesOfAContextCanBeListed

set_option autoImplicit false

namespace APFSib.OneContextMadeFiner

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant Filter

variable {n : ℕ} (m : Made) (e : NNReal) (C : ℕ → NNReal) (hC : ∀ g, e * (2 * g : ℕ) ≤ C g) (T : Outs n → List (Hold n))

include hC in
/-- **1. Any loops at all are one context made finer.** -/
theorem any_loops_are_one_context_made_finer (L : ℕ → ℕ) (S : ℕ → List (List (RMove n))) (h : ∀ i, LoopNum (L i) (S i))
    (pos : ∀ i, 1 ≤ (S i).length) : IsOneContextMadeFiner m e C T L S pos :=
  ⟨size_grows S pos,
    fun _ => ⟨every_state_is_held_in_a_wider_context m _, fun _ w => ⟨fun x y o => the_same_words_can_follow m e C hC _ x y o w,
      on_the_first_rings_the_records_are_the_same _ (fun _ => rfl) w, a_carried_word_has_the_same_bill e _ w⟩⟩,
    fun _ p => first_many _ p, fun _ _ hi q => each_context_is_held_in_the_next S pos hi q,
    fun i _ hi p => each_loop_keeps_its_turn S hi (L i) (h i) p,
    fun _ _ hi o p => ⟨(the_finer_test_keeps_the_coarser_records S pos T o p hi).2, the_bill_is_the_same_for_each_copy S T e o p hi⟩,
    fun i j k q x hx hr => the_way_is_run_for_nothing S m e C i j k q x hx hr,
    going_by_a_third_is_going_direct S, fun _ _ _ hi hj q => each_way_is_held_in_the_next S pos hi hj q⟩

include hC in
/-- **2. The circle from one context made finer.** For every turn `u` of ring `r` there are loops, each turning that ring and
leaving the others, that are one context made finer, and whose scores settle at `u`: in the context where loop `k` is first
met, what loop `k` makes of a preparation, for each run it is scored against, comes to the preparation with ring `r` turned
by `u`. The family is one of those whose group is `SO(2)`. -/
theorem every_turn_of_a_ring_is_had_by_one_context_made_finer (r : Fin n) (u : Circle) :
    ∃ (s : SettledOne r) (L : ℕ → ℕ) (S : ℕ → List (List (RMove n))) (pos : ∀ i, 1 ≤ (S i).length),
      oneSettledAt r s = u ∧ (∀ i, LoopNum (L i) (S i) ∧ doing s.1.1 i = turnOf (L i) (S i) ∧ ∃ z : ℂ, turnOf (L i) (S i) = turnOne r z) ∧
      IsOneContextMadeFiner m e C T L S pos ∧
      ∀ p : Outs n, Tendsto (fun k => ((times' S k k * L k : ℕ) : ℝ)⁻¹ •
        famNum (members (size S k) (doneTo (holdsOf (stage S k k)) (many p (size S k))))) atTop (nhds (turnOne r (u : ℂ) *ᵥ phases p)) := by
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  obtain ⟨s, hs⟩ := every_turn_of_the_one_ring_is_settled_at r u
  choose L S h d using fun i => (s.1.1 i).2
  have pos : ∀ i, 1 ≤ (S i).length := fun i => a_loop_has_a_member hn _ _ (h i)
  have d' : ∀ i, doing s.1.1 i = turnOf (L i) (S i) := d
  refine ⟨s, L, S, pos, hs, fun i => ⟨h i, d' i, ?_⟩, any_loops_are_one_context_made_finer m e C hC T L S h pos, fun p => ?_⟩
  · obtain ⟨z, hz⟩ := s.2 i
    exact ⟨z, (d' i).symm.trans hz⟩
  · have a : (fun k => ((times' S k k * L k : ℕ) : ℝ)⁻¹ • famNum (members (size S k) (doneTo (holdsOf (stage S k k)) (many p (size S k))))) =
        fun k => doing s.1.1 k *ᵥ phases p := by
      funext k
      have l0 : ((times' S k k * L k : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (times_pos S pos le_rfl) (h k).1).ne'
      rw [each_loop_keeps_its_turn S le_rfl (L k) (h k) p, smul_smul, inv_mul_cancel₀ l0, one_smul, d' k]
    rw [a]
    have t := it_settles_there s.1
    rw [settled_one, hs] at t
    have c : Continuous fun M : Mt n => M *ᵥ phases p := by fun_prop
    exact (c.tendsto _).comp t

end APFSib.OneContextMadeFiner
