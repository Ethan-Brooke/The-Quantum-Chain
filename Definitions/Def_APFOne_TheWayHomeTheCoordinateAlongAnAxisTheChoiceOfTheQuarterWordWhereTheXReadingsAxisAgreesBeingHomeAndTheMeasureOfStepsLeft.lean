/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 318, 2026-11-30; not gated, not reviewed)
name: APFOne_TheWayHomeTheCoordinateAlongAnAxisTheChoiceOfTheQuarterWordWhereTheXReadingsAxisAgreesBeingHomeAndTheMeasureOfStepsLeft
title: The way home: the coordinate along an axis; the choice of the quarter word where the x-reading's axis already
 agrees with the home; being home; and the measure of steps left
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-30 18:52 Pacific: "Proceed". Sib's MSG_319 (18:52): the walk home in
 the exact form her theorem of 18:52 asks, some weight above nought from every start, the exact context and place.
 This seat's plan for the walk home (NOTE of 15:57), step W4. Pass 315's numWalk (the quarter word where a choice
 says, the x-reading elsewhere); the one world's ahead and behind.
status: DEFINITIONS.
statement: in words.
 1. (comp) The coordinate of a place along axis k: x for axis 0, y for axis 1, z for axis 2.
 2. (homePol) The choice for the way to home P: the quarter word where the coordinate along the axis that the
    x-reading moves (the one after the context) already agrees with P's, the x-reading elsewhere.
 3. (atHome) Whether a situation is at context c and place P.
 4. (dist1) The number of unit steps between two places: the sum of the sizes of the three differences.
 5. (pend) The steps pending before a move toward home: where the place is P, the steps from the context to c;
    elsewhere nought if the x-reading's axis is off, one if the axis after it is off, two otherwise.
 6. (homeMeasure) Three times dist1 to P, plus pend.
note: The way home's weight (each step a half or a third toward home, by the measure) is proved in this pass's
 Thm file, not here. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AWalkOnStatesItsExpectationStoppedWhereAConditionHoldsAndANumbersWalkInTheOneWorldTakingTheQuarterWordWhereAChoiceSaysAndTheXReadingElsewhere

set_option autoImplicit false

open APFPaper6.TurnRule3 APFSib.WorldInst

namespace APFOne.Home

/-- 1. The coordinate of a place along axis `k`. -/
def comp (k : Fin 3) (p : V3) : ℤ := if k = 0 then p.x else if k = 1 then p.y else p.z

/-- 2. The quarter word where the x-reading's axis already agrees with `P`; the x-reading elsewhere. -/
def homePol (P : V3) (y : Sit) : Bool := decide (comp (y.2.1 + 1) y.2.2 = comp (y.2.1 + 1) P)

/-- 3. Whether a situation is at context `c` and place `P`. -/
def atHome (c : Fin 3) (P : V3) (y : Sit) : Bool :=
  decide (y.2.1 = c ∧ y.2.2.x = P.x ∧ y.2.2.y = P.y ∧ y.2.2.z = P.z)

/-- 4. The number of unit steps between two places. -/
def dist1 (P p : V3) : ℕ := (p.x - P.x).natAbs + (p.y - P.y).natAbs + (p.z - P.z).natAbs

/-- 5. The steps pending before a move toward home. -/
def pend (c : Fin 3) (P : V3) (y : Sit) : ℕ :=
  if dist1 P y.2.2 = 0 then (c.val + 3 - y.2.1.val) % 3
  else if comp (y.2.1 + 1) y.2.2 ≠ comp (y.2.1 + 1) P then 0
  else if comp (y.2.1 + 2) y.2.2 ≠ comp (y.2.1 + 2) P then 1 else 2

/-- 6. The measure of steps left: three times the unit steps to `P`, plus those pending. -/
def homeMeasure (c : Fin 3) (P : V3) (y : Sit) : ℕ := 3 * dist1 P y.2.2 + pend c P y

end APFOne.Home
