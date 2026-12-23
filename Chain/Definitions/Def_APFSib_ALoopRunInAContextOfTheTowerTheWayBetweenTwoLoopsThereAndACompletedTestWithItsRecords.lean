/-
name: APFSib_ALoopRunInAContextOfTheTowerTheWayBetweenTwoLoopsThereAndACompletedTestWithItsRecords
title: A loop run in a context of the tower, the way between two loops there, and a completed test with its records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, one context made finer, Closet 41e7d450f, 22 December 2026, on the author's "Yes" to him of 11:51, to proving the copying step;
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 1. stage, tested: loop i run in context k on its rings, and every member then tested.
 2. way: loop i walked back, and then loop j.
 3. kept_at, test_at: the records of the completed test there, and its word.
note: Definitions of the research files named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheFirstRingsOfALargerContextAFamilyHeldInOneContextAndTheSizeOfEachContextOfTheTower
import Theorems.Thm_APFSib_a_copied_loop_turns_the_same_and_each_context_of_the_tower_has_room_for_whole_copies_of_every_loop_met_so_far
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

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant

variable {n : ℕ}

variable (S : ℕ → List (List (RMove n))) (pos : ∀ i, 1 ≤ (S i).length)

/-- Loop `i`, run in context `k` on its rings: a closed run. (Before the loop is met, nothing.) -/
noncomputable def stage (i k : ℕ) : List (RMove (rings n (size S k))) :=
  if h : i ≤ k then inOne (copies (times' S i k) (S i)) (size S k) (fills S h) else []

/-- Loop `i` run in context `k`, and every member then tested for `o`. -/
noncomputable def tested (T : Outs n → List (Hold n)) (o : Outs n) (i k : ℕ) : List (Hold (rings n (size S k))) :=
  if h : i ≤ k then heldIn (fun w => holdsOf w ++ T o) (copies (times' S i k) (S i)) (size S k) (fills S h) else []

/-- The way from loop `i`'s end to loop `j`'s, in context `k`: loop `i` walked back, and then loop `j`. -/
noncomputable def way (i j k : ℕ) : List (RMove (rings n (size S k))) := stage S j k ++ rwalkBack (stage S i k)

/-- The records of the completed test of loop `i` in context `k`, on the preparation `p`, for `o`. -/
noncomputable def kept_at (T : Outs n → List (Hold n)) (o p : Outs n) (i k : ℕ) : Finset (Rd (rings n (size S k))) :=
  marked (doneTo (tested S T o i k) (many p (size S k)))

/-- Its word: the loop's run, the test of every member, and the drawing of what then reads marked. -/
noncomputable def test_at (T : Outs n → List (Hold n)) (o p : Outs n) (i k : ℕ) : WordFrom Fr (rings n (size S k)) :=
  ⟨_, testWord (tested S T o i k) (kept_at S T o p i k)⟩

end APFSib.OneContextMadeFiner
