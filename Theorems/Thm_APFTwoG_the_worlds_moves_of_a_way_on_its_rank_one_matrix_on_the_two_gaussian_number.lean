/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFTwoG_the_worlds_moves_of_a_way_on_its_rank_one_matrix_on_the_two_gaussian_number
title: The K5 step: a way's number read up to a common phase is its rank-one matrix, and a move's map on a way's
 matrices is forced to be its conjugation, restated on two whole Gaussian numbers per heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 17:25 Pacific: "proceed", to Sib's question "Shall I restate the K4 and K5 ends
 on two Gaussian numbers per heading now, and answer Auditor 194A?" (the builder's tee-up of 17:17, advice (1)).
 RESTATED from
 Thm_APFSib_the_K5_step_a_ways_number_read_up_to_a_common_phase_is_its_rank_one_matrix_and_a_moves_map_on_a_ways_matrices_is_forced_to_be_its_conjugation
 by the table of Def_APFTwoG_AWaysNumberAsTwoWholeGaussianNumbersOneForEachHeadingTheirSumAndWholeMultiples: Num4 ->
 NumG, nadd -> gadd, nscale -> gscale, and the namespaces that touch the number moved under APFTwoG. Changed beyond
 the table: only the_worlds_moves_of_a_way_on_its_rank_one_matrix is kept, in APFTwoG.TheKFiveStep; it uses the
 original file's a_moves_conjugation_on_a_rank_one_matrix, which does not touch the number; cpart is the restated one.
 checks/RESTATEMENT_DIFF.txt shows every line.
status: PROVED (standard axioms).
statement: in words. A way's number is its two complex parts v; its rank-one matrix is v times v's conjugate (v v†).
 1. A common phase leaves the rank-one matrix as it was. 2. Two numbers with one rank-one matrix differ by a common
 phase. So the rank-one matrix reads a way's number exactly up to a common phase: no more, no less. 3. A move W of a
 way's number takes its rank-one matrix to the rank-one matrix of the moved number by the conjugation X ↦ W X W†. 4.
 Two complex-linear maps of a way's matrices that agree on every rank-one matrix are one map: the rank-one matrices
 span. (Four suffice: those of (1, 0), (0, 1), (1, 1) and (1, i).) 5. So a complex-linear map of a way's matrices does
 what a move W does on every number's rank-one matrix exactly when it is W's conjugation. Nothing is left to choose.
 6. The world's own moves of a way (row 1589, statement 1: the turn, the knock, a making's two sides) take a number's
 rank-one matrix to its moved number's rank-one matrix by the conjugations of row 1588's supplied moves. 7. The maps
 the turn and the knock force on a way's matrices are exactly row 1588's supplied moves, and the map a making forces
 is exactly its outcome there. 8. So row 1588's K5 target is met by the maps the world's moves of a way force on a
 way's matrices.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFTwoG_the_turn_the_making_and_the_knock_read_in_complex_numbers_on_the_two_gaussian_number
import Theorems.Thm_APFSib_the_K5_step_a_ways_number_read_up_to_a_common_phase_is_its_rank_one_matrix_and_a_moves_map_on_a_ways_matrices_is_forced_to_be_its_conjugation

set_option autoImplicit false

namespace APFTwoG.TheKFiveStep

open APFOne.Choi APFSib.Place APFSib.KFiveTarget Matrix Complex APFPaper6.TurnRule3

/-- **6.** The world's own moves of a way, read on a number's rank-one matrix: the turn, a making and the knock
take it to the moved number's rank-one matrix by the conjugations of row 1588's supplied moves and outcomes. -/
theorem the_worlds_moves_of_a_way_on_its_rank_one_matrix (q : NumG) (s : Bool) :
    conjL relayM (vecMulVec (APFTwoG.Place.cpart q) (star (APFTwoG.Place.cpart q))) =
      vecMulVec (APFTwoG.Place.cpart (APFTwoG.MarkWorld.relay q)) (star (APFTwoG.Place.cpart (APFTwoG.MarkWorld.relay q))) ∧
    outcomes s (vecMulVec (APFTwoG.Place.cpart q) (star (APFTwoG.Place.cpart q))) =
      vecMulVec (APFTwoG.Place.cpart (APFTwoG.MarkWorld.partOn s q)) (star (APFTwoG.Place.cpart (APFTwoG.MarkWorld.partOn s q))) ∧
    conjL (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (vecMulVec (APFTwoG.Place.cpart q) (star (APFTwoG.Place.cpart q))) =
      vecMulVec (APFTwoG.Place.cpart ⟨-q.x, q.r, -q.z, q.y⟩) (star (APFTwoG.Place.cpart ⟨-q.x, q.r, -q.z, q.y⟩)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [APFSib.TheKFiveStep.a_moves_conjugation_on_a_rank_one_matrix, APFTwoG.KFiveTarget.the_turns_matrix_is_the_relay_read_in_complex_numbers]
  · show conjL (sideM s) _ = _
    rw [APFSib.TheKFiveStep.a_moves_conjugation_on_a_rank_one_matrix, APFTwoG.KFiveTarget.the_side_matrix_is_the_making_read_in_complex_numbers]
  · rw [APFSib.TheKFiveStep.a_moves_conjugation_on_a_rank_one_matrix, APFTwoG.KFiveTarget.i_times_the_identity_is_the_knock_read_in_complex_numbers]

