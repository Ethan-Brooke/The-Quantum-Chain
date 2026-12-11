/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-09; carried into the master tree by the builder, 2026-12-09 14:36; not gated, not reviewed)
name: APFOccupant_TheUnitWaysOnAHeadingAsAnOccupantCalculusTheirReverseKnockAndNumber
title: The unit ways on a heading as an occupant calculus: their reverse, knock and number
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side-tree theorem file "the occupant's calculus, tested" (side note 001; file sha256
 322d41c0dd39e17f3534bb109dd359a002e1e1115e464c0240373bd074290ad8 at her seat as carried): her one definition,
 unitWaysOnAHeading, moved here unchanged so that the master's theorem file holds no definition. The author to this
 seat, 2026-12-09 14:30 Pacific: "Confirmed proceed".
status: SUPPLIED definition. Nothing here is an input.
statement: unitWaysOnAHeading: a way is its two output marks; its reverse crosses both; its knock turns the outputs
 a quarter; its number is the Gaussian number of their signs.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheOccupantsCalculusEachWayReadAsAWholeGaussianNumberItsReverseAsMinusItsKnockAsTimesIATallyAsTheSumARunAsTheProduct
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence
import Definitions.Def_APFMark_TwoModulatorsReadAsTheNumberOfAPlaceOfTheGridWorld
import Definitions.Def_APFSib_ATallyOfUnitWaysAtAPlaceEachTheModulatorsTwoOutputsOnAHeadingItsNumberTheOverlapOfTwoWaysAndTheScoreOfTwoTalliesSummedOverPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFOccupant.Test

open APFOccupant APFOccupant.OccupantCalculus APFOriented

/-- **1. The unit ways on one heading meet the calculus.** A way is its two output marks; its number is the Gaussian
number of their signs; crossed on both outputs it is minus the way; knocked, its outputs turn a quarter, and it is `i`
times the way. -/
def unitWaysOnAHeading : OccupantCalculus (Bool × Bool) where
  rev w := (!w.1, !w.2)
  knock w := (!w.2, w.1)
  num w := ⟨APFMark.Inside.signZ w.1, APFMark.Inside.signZ w.2⟩
  num_rev := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  num_knock := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl

end APFOccupant.Test
