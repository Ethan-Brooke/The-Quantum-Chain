/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_TheMovesOnePlaceAcrossTheTubeAndAlongItAndTheCrossedControlAtEveryPlace
title: The moves one place across the tube, along either of the two axes across it, and one place along it; and the
 crossed control held at every place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 19:51: "Yes", to Sib's question "Shall I take P8 next and test whether record
 135's H gives the opposed side, or proves it can't?". The tube form and H are the master's (APFOne.TubesInSpace:
 tubeFlux, keeps3, act, H3; record 135 (b)). The crossed control is the joint of Sib 575 section 2 (Closet f8b239d).
status: SUPPLIED definitions, this seat's. Nothing is derived from the inputs. The tube form's tubes run along the
 third axis (axis 2), so the first two axes are the axes across the tube.
statement: in words.
 1. acrossX p: the place one step from p along the first axis, across the tube.
 2. acrossY p: the place one step from p along the second axis, across the tube.
 3. alongZ p: the place one step from p along the third axis, along the tube.
 4. crossedEverywhere: the crossed control, (⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩), held at every place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheTwentyFourProperTurnsOfTheGridOnPlacesAndOnSquaresAFluxKeptByATurnAndMoveAndEveryPlaceAlikeInSpace
import Definitions.Def_APFSib_TheJointLaidAlongTheNextAxisBothWaysRelayedTheCommonCorner

set_option autoImplicit false

namespace APFSib.TheSideAcrossTheTube

open APFOne.TubesInSpace

/-- 1. One place across the tube, along the first axis. -/
def acrossX (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := vadd3 p (1, 0, 0)

/-- 2. One place across the tube, along the second axis. -/
def acrossY (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := vadd3 p (0, 1, 0)

/-- 3. One place along the tube. -/
def alongZ (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := vadd3 p (0, 0, 1)

/-- 4. The crossed control held at every place. -/
def crossedEverywhere : ℤ × ℤ × ℤ → APFPaper6.TwoWays.Joint2 := fun _ =>
  (⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩)

end APFSib.TheSideAcrossTheTube
