/-
name: APFSib_TheFirstRingsOfALargerContextAFamilyHeldInOneContextAndTheSizeOfEachContextOfTheTower
title: The first rings of a larger context, a family held in one context, and the size of each context of the tower
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, one context made finer, Closet 41e7d450f, 22 December 2026, on the author's "Yes" to him of 11:51, to proving the copying step;
 research, carried under record 196. Definitions are placed apart from theorems, in layers. No statement is changed.
status: definitions only.
statement: in words.
 1. first: the rings of N members, as the first rings of N'.
 2. heldIn, inOne: each member's holds on its own rings, in a context of N members; and the same as one closed run.
 3. size, times': how many members the k-th context has, and how often the i-th loop is copied there.
note: Definitions of the research files named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ANarrowerContextsRingsAmongAWidersAWordCarriedThereAndAStateThatLiesOverAState
import Theorems.Thm_APFSib_fewer_members_take_no_more_rings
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

/-- The rings of `N` members, as the first rings of `N'`. -/
def first {N N' : ℕ} (h : N ≤ N') : Fin (rings n N) ↪ Fin (rings n N') := Fin.castLEEmb (rings_mono h)

/-- Each member's holds on its own rings, in a context of `N` members. -/
def heldIn (f : List (RMove n) → List (Hold n)) (S : List (List (RMove n))) (N : ℕ) (h : S.length = N) : List (Hold (rings n N)) :=
  h ▸ sideRuns f S

/-- The same as a closed run. -/
noncomputable def inOne (S : List (List (RMove n))) (N : ℕ) (h : S.length = N) : List (RMove (rings n N)) :=
  (holds_are_a_run (heldIn holdsOf S N h)).choose

/-- The size of each context of the tower: twice as many members and more, enough for each loop met so far to be copied into. -/
def size (S : ℕ → List (List (RMove n))) : ℕ → ℕ
  | 0 => (S 0).length
  | k + 1 => 2 * (S (k + 1)).length * size S k

/-- How often loop `i` is copied in context `k`. -/
def times' (S : ℕ → List (List (RMove n))) (i k : ℕ) : ℕ := size S k / (S i).length

end APFSib.OneContextMadeFiner
