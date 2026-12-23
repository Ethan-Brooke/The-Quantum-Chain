/-
name: APFAuditor_between_any_two_loops_there_is_a_loop_and_the_way_through_a_third_scores_as_the_direct_way
title: Between any two loops there is a loop, and the way through a third scores as the direct way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 287, Closet 3b77de3c4, 22 December 2026; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. between: back by S and on by Q is a loop; and S followed by it scores as L times L copies of Q, where L is the reference of S.
 2. triangle: the way from S to V through a loop Q of reference M scores as M times M copies of the direct way.
note: The references stay in view. Each entry is a full run, and the launches are not pooled. The bound name of a matrix is written Un, as the gate asks. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheLoopThatLeadsFromOneLoopToAnother
import Theorems.Thm_APFBuilder_K3s_loops_are_made_of_full_runs_from_the_seat_on_the_same_rings_each_at_no_more_than_the_whole_bill_and_so_is_the_later_test_that_sees_a_turn
import Definitions.Def_APFAuditor_TheFullWordOfOneEntryFromTheSeatWhatItDrawsWhatItPaysAndTheTableOfAFamily
import Theorems.Thm_APFAuditor_each_entry_of_K2s_comparison_is_one_full_run_from_the_seat_on_the_same_rings_and_the_ratio_of_the_two_sums_is_the_states_reading
import Definitions.Def_APFSib_TheEffectiveGroupOfOneRingAndOfOneRingTurnedAloneAsTheRotationsOfARealPair
import Definitions.Def_APFSib_TheTurnASettledFamilyGivesOneRingAndTheSettledFamiliesAsTheUnitaryGroupOfTheRings
import Definitions.Def_APFSib_TheSettledFamiliesWhoseLoopsTurnOneRingAndLeaveTheOthers
import Definitions.Def_APFSib_TheGroupOfSettledFamiliesWhereTheySettleThoseThatKeepOneRingThoseThatTurnOneRingAloneAndRingZeroTurnedWithTheRest
import Definitions.Def_APFSib_TheTableOfATurnsCompletedScoresAFamilyOfLoopsThatSettlesAndReadingsHeldSideBySide
import Definitions.Def_APFSib_TheTurnWhoseHalfHasAGivenSlopeAndTheMovesOfAContextCanBeListed
import Theorems.Thm_APFSib_K3_with_the_circle_exact_on_the_rebuilt_occupant_the_settled_families_of_loops_of_one_ring_are_SO2_and_the_other_clauses_together
import Definitions.Def_APFSib_TheSignedCountOfOneRingWhatItsFirstOutputShowsTheTurnOfOneRingAndOneRingTurnedAgainstTheOthers
import Definitions.Def_APFSib_CayleysTurnOfAMatrixAndTheSetOfTurnsThatLoopsMake
import Definitions.Def_APFSib_TheGroupOfLoopsAFamilyTakenManyTimesAndACommonTurn
import Definitions.Def_APFSib_AFamilyWalkedBackOneFamilyAfterAnotherALoopAgainstItsReferenceAndTheTurnItMakes

set_option autoImplicit false

namespace APFAuditor.Links287

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies Matrix

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K2OneRun APFSib.K3OnTheOccupant APFAuditor.Fixed284

variable {n : ℕ} (eps : ℝ) (he : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ q, Tests (T q) q)

include he hT in
theorem between (L M : ℕ) (S Un : List (List (RMove n)))
    (h : IsLoop eps T L S) (g : IsLoop eps T M Un) :
    IsLoop eps T (M * L) (link S Un) ∧
    StrongEq eps T (then_ S (link S Un)) (copies (L*L) Un) := by
  have H := (loop_iff eps he T hT L S).mp h
  have G := (loop_iff eps he T hT M Un).mp g
  constructor
  · exact (loop_iff eps he T hT _ _).mpr (loop_then L M _ Un (loop_back L S H) G)
  · rw [(strongly_equivalent_exactly_when_scored_alike eps he T hT _ _).2, link,
      then_num, then_num, back, runNum_back, Matrix.mul_assoc, H.2, Matrix.mul_smul, Matrix.mul_one,
      copies_num, Nat.cast_mul]

include he hT in
theorem triangle (M : ℕ) (S Un V : List (List (RMove n))) (g : IsLoop eps T M Un) :
    StrongEq eps T (then_ (link S Un) (link Un V)) (copies (M*M) (link S V)) := by
  have G := (loop_iff eps he T hT M Un).mp g
  rw [(strongly_equivalent_exactly_when_scored_alike eps he T hT _ _).2,
    link, link, link, then_num, then_num, then_num, copies_num, then_num,
    show runNum (back Un) = (runNum Un)ᴴ by rw [back, runNum_back], Matrix.mul_assoc, ← Matrix.mul_assoc (runNum Un)ᴴ, G.2,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Nat.cast_mul]

end APFAuditor.Links287
