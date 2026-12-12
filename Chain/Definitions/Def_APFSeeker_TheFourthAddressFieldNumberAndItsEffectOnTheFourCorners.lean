/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheFourthAddressFieldNumberAndItsEffectOnTheFourCorners
title: The incoming joint field and the fourth-address making in the chain's four-corner coordinates
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, the original second-way grid making and Sib's joint matrix, corners and score.
status: Coordinate readings of the existing joint and matrix.
statement: The four Gaussian components come from the two-by-two matrix of the native joint. The effect is the positive second-way making in that same order.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoWaysAtAPlaceAsPaper5sJointFragmentMixturesOfJointsHeldThereAndPairsOfWordsReadAtEveryPairOfPlacesAndSides
import Definitions.Def_APFSib_JointsAtAPlaceAsTwoByTwoGaussianIntegerMatricesAndASecondWayOperationAsTheMatrixOfItsRows
import Definitions.Def_APFSib_K2ReadoutTwoEndedScoresOnTheRingWordsAWalkBackOfARunAndAStateAtANumber

set_option autoImplicit false
open APFPaper6.TwoWays (Joint2)
open APFSib.JointBridge (corners)
open APFSib.Place (makingM)
open APFSib.JointsAsMatrices (toM)

namespace Seeker.Field121

/-- The Gaussian entries in the existing corner order of the actual incoming joint. -/
def fieldNumber (J : Joint2) (k : Fin 4) : GaussianInt :=
  toM J (corners.symm k).1 (corners.symm k).2

/-- The original positive second-way projector expressed on the ordered four entries. -/
noncomputable def addressEffect : Matrix (Fin 4) (Fin 4) ℂ :=
  (makingM false true).submatrix corners.symm corners.symm

end Seeker.Field121
