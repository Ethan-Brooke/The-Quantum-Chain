/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFTwoG_the_turn_the_making_and_the_knock_read_in_complex_numbers_on_the_two_gaussian_number
title: A K5 target on the joint is met by the supplied moves of a way; the turn keeps the trace up to two; adding the
 transpose breaks clause 31, restated on two whole Gaussian numbers per heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 17:25 Pacific: "proceed", to Sib's question "Shall I restate the K4 and K5 ends
 on two Gaussian numbers per heading now, and answer Auditor 194A?" (the builder's tee-up of 17:17, advice (1)).
 RESTATED from
 Thm_APFSib_a_K5_target_on_the_joint_is_met_by_the_supplied_moves_of_a_way_the_turn_keeps_the_trace_up_to_two_and_adding_the_transpose_breaks_clause_31
 by the table of Def_APFTwoG_AWaysNumberAsTwoWholeGaussianNumbersOneForEachHeadingTheirSumAndWholeMultiples: Num4 ->
 NumG, nadd -> gadd, nscale -> gscale, and the namespaces that touch the number moved under APFTwoG. Changed beyond
 the table: only the three theorems that touch the number are kept; the namespace APFSib.KFiveTarget is moved to
 APFTwoG.KFiveTarget; cpart is the restated one. checks/RESTATEMENT_DIFF.txt shows every line.
status: PROVED for the supplied matrices of a way; research row under record 196. Not an end; no end imports it.
statement: (1) The supplied matrices are the world's moves read in complex numbers: the turn's matrix sends a way's
 number to its relay, the matrix that keeps a side sends it to that side's part, and i times the identity sends it to
 its knock. (2) The Choi matrix tells maps of one way apart, and every matrix of the joint is the Choi matrix of one.
 (3) The turn keeps the trace up to two; the knock keeps it. (4) A making's two outcomes share out the trace. (5) The
 supplied moves and outcomes meet the K5 target. (6) Adding the transpose to any set of moves breaks clause 31, though
 the transpose keeps the trace: the target is not met by every map. (7) A making's two side matrices are their own
 adjoints, each kept by doing it twice, and add to the identity: one measurement's effects, in the shape row 647 asks
 of the far end.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AK5TargetOnTheJointTheChoiCornerFaithfulAndFullTheLocalIdentityExtensionTheMovesPositiveAtEveryReferenceAndTheTraceAccountedForTheSuppliedMovesOfAWay
import Definitions.Def_APFTwoG_MarkAndMakingOnTheTwoGaussianNumber
import Definitions.Def_APFTwoG_AWaysTwoGaussianNumberReadAsTwoComplexNumbers

set_option autoImplicit false

namespace APFTwoG.KFiveTarget

open APFOne.Choi APFSib.Place Matrix Complex APFPaper6.TurnRule3

/-- 1. The turn's matrix sends a way's number to its relay. -/
theorem the_turns_matrix_is_the_relay_read_in_complex_numbers (q : NumG) :
    relayM *ᵥ APFTwoG.Place.cpart q = APFTwoG.Place.cpart (APFTwoG.MarkWorld.relay q) := by
  funext i
  fin_cases i <;>
    simp [relayM, APFTwoG.Place.cpart, APFTwoG.MarkWorld.relay, mulVec, dotProduct, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> ring

/-- 1. The matrix that keeps a side sends a way's number to that side's part. -/
theorem the_side_matrix_is_the_making_read_in_complex_numbers (s : Bool) (q : NumG) :
    sideM s *ᵥ APFTwoG.Place.cpart q = APFTwoG.Place.cpart (APFTwoG.MarkWorld.partOn s q) := by
  funext i
  cases s <;> fin_cases i <;>
    simp [sideM, ix, APFTwoG.Place.cpart, APFTwoG.MarkWorld.partOn, mulVec, dotProduct, single_apply] <;>
    exact Complex.ext (by simp) (by simp)

/-- 1. `i` times the identity sends a way's number to its knock: both parts turned a quarter. -/
theorem i_times_the_identity_is_the_knock_read_in_complex_numbers (q : NumG) :
    (I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ APFTwoG.Place.cpart q = APFTwoG.Place.cpart ⟨-q.x, q.r, -q.z, q.y⟩ := by
  funext i
  fin_cases i <;> simp [APFTwoG.Place.cpart, mulVec, dotProduct, Fin.sum_univ_two] <;> apply Complex.ext <;> simp

