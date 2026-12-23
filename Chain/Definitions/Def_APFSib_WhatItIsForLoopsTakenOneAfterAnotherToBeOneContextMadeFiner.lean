/-
name: APFSib_WhatItIsForLoopsTakenOneAfterAnotherToBeOneContextMadeFiner
title: What it is for loops, taken one after another, to be one context made finer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, one context made finer, Closet 41e7d450f, 22 December 2026, on the author's "Yes" to him of 11:51, to proving the copying step;
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 IsOneContextMadeFiner: every context holds the last, with the same words, records and bills; each preparation, loop and test there is the next's on
 its first rings; each loop does its own turn; in each context a free run leads from any loop to any other, and by a third is direct.
note: Definitions of the research files named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ALoopRunInAContextOfTheTowerTheWayBetweenTwoLoopsThereAndACompletedTestWithItsRecords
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

/-- Any loops, taken one after another, as one context made finer. -/
def IsOneContextMadeFiner (L : ℕ → ℕ) (S : ℕ → List (List (RMove n))) (pos : ∀ i, 1 ≤ (S i).length) : Prop :=
  -- every context holds the last. Every state of the smaller has one of the larger over it. The smaller's words can follow
  -- the one exactly when they can follow the other, with the very same records and the same bill
  (∀ k, size S k < size S (k + 1)) ∧
  (∀ k, (∀ x : StM m (rings n (size S k)), ∃ y, Over m (first (size_grows S pos k).le) x y) ∧
    ∀ (j : ℕ) (w : Word Fr (rings n (size S k)) j),
      (∀ x y, Over m (first (size_grows S pos k).le) x y →
        (CtM m e C _ x ⟨j, w⟩ ↔ CtM m e C _ y ⟨_, carry (first (size_grows S pos k).le) w⟩)) ∧
      resource _ ⟨_, carry (first (size_grows S pos k).le) w⟩ = resource _ ⟨j, w⟩ ∧
      calibration e (rings n (size S (k + 1))) (resource _ ⟨_, carry (first (size_grows S pos k).le) w⟩) = calibration e (rings n (size S k)) (resource _ ⟨j, w⟩)) ∧
  -- each preparation is the next context's, on the first rings; and so is each loop, whatever was prepared
  (∀ (k : ℕ) (p : Outs n), only (first (size_grows S pos k).le) (many p (size S (k + 1))) = many p (size S k)) ∧
  (∀ i k, i ≤ k → ∀ q, only (first (size_grows S pos k).le) (doneTo (holdsOf (stage S i (k + 1))) q) =
    doneTo (holdsOf (stage S i k)) (only (first (size_grows S pos k).le) q)) ∧
  -- in every context a loop does its own turn
  (∀ i k, i ≤ k → ∀ p : Outs n, famNum (members (size S k) (doneTo (holdsOf (stage S i k)) (many p (size S k)))) =
    ((times' S i k * L i : ℕ) : ℝ) • (turnOf (L i) (S i) *ᵥ phases p)) ∧
  -- each completed test keeps every record it kept before, by the same name; its bill and the whole bill both go by the copies
  (∀ i k, i ≤ k → ∀ o p : Outs n, resource _ (test_at S T o p i k) ⊆ resource _ (test_at S T o p i (k + 1)) ∧
    calibration e (rings n (size S k)) (resource _ (test_at S T o p i k)) =
      (times' S i k : NNReal) * (e * (((S i).map fun w => (marked (doneTo (holdsOf w ++ T o) p)).card).sum : ℕ)) ∧
    calibration e (rings n (size S k)) (resource _ (whole (rings n (size S k))).val) = (times' S i k : NNReal) * (e * (2 * ((S i).length * n) : ℕ))) ∧
  -- in each context a run leads from any loop's end to any other's, for nothing
  (∀ i j k q, ∀ x : StM m (rings n (size S k)), x.2 = ∅ → readAgainst (m.outs _ x.1) = doneTo (holdsOf (stage S i k)) q →
    ∃ y : StM m (rings n (size S k)), y.2 = ∅ ∧ readAgainst (m.outs _ y.1) = doneTo (holdsOf (stage S j k)) q ∧
      Executes (stepM m) (after (holdsOf (way S i j k)) (Word.nil _)) x y ∧
      CtM m e C _ x ⟨_, after (holdsOf (way S i j k)) (Word.nil _)⟩ ∧
      calibration e (rings n (size S k)) (resource _ ⟨_, after (holdsOf (way S i j k)) (Word.nil _)⟩) = 0) ∧
  -- going by a third is going direct; and each way is the next context's, on the first rings
  (∀ i j l k q, doneTo (holdsOf (way S j l k)) (doneTo (holdsOf (way S i j k)) q) = doneTo (holdsOf (way S i l k)) q) ∧
  ∀ i j k, i ≤ k → j ≤ k → ∀ q, only (first (size_grows S pos k).le) (doneTo (holdsOf (way S i j (k + 1))) q) =
    doneTo (holdsOf (way S i j k)) (only (first (size_grows S pos k).le) q)

end APFSib.OneContextMadeFiner
