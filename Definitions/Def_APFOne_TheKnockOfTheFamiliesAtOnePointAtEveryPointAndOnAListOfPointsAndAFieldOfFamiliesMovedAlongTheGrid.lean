/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFOne_TheKnockOfTheFamiliesAtOnePointAtEveryPointAndOnAListOfPointsAndAFieldOfFamiliesMovedAlongTheGrid
title: On the chain's field of families: the knock of the families at one point, at every point and at each point
 of a list, a field of families moved along the grid, and the field of numbers a field of families holds
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-07 22:08 Pacific: "Yes, need to get this on the tree",
 to this seat's plan of 22:06: K4's commuting, unital and shared-turn clauses on the chain's field end, from
 record 122. A direction; not a ruling. On file and used: the chain's field end, the family on Spencer-Brown's ring
 (FamilyField, Ctx2, tallyOf, and statement 8 of its theorem file, the end E5); APFPaper5.K1.SideAndRing.knock, the ring's
 knock; record 122, the author's ruling of 6 December 09:20 Pacific that a hold is the occupant's own step of
 re-entry; Sib's MSG 230 and 231 (R2Derive, R2Occupant), whose argument is restated here on the chain's objects.
status: SUPPLIED definitions, each a typing choice of this seat and none ruled. They name operations on the chain's
 own field of families; nothing here adds a step to any world.
statement: definitions only, and no claim.
 1. knockCtx c: a context of two rings with both rings knocked.
 2. knockAtPoint q FF: the field of families with every context at the point q knocked, and every other point
    left as it was, points compared coordinate by coordinate. The occupant's own knock, at its point.
 3. knockEveryPoint FF: every context at every point knocked. The common knock of the chain's field end.
 4. knockOnList L FF: knockAtPoint taken at each point of the list L in turn.
 5. moveBy d FF: the field of families moved along the grid by the whole point d.
 6. numField FF: the number of the tally of the families at each point.
note: Beside the chain, not under it. No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AFamilyOnSpencerBrownsRingContextsOfTwoRingsTheWaysEachHoldsTheTallyTheyHoldTheirCountsAndAFieldOfThem

set_option autoImplicit false

namespace APFOne.OnePointKnock

open APFOne.FamilyOnTheRing
open APFPaper6.TurnRule3 (V3 Num4)

/-- 1. A context of two rings with both rings knocked. -/
def knockCtx (c : Ctx2) : Ctx2 := (APFPaper5.K1.SideAndRing.knock c.1, APFPaper5.K1.SideAndRing.knock c.2)

/-- 2. Every context at the point `q` knocked; every other point as it was. Points are compared coordinate by
coordinate. -/
def knockAtPoint (q : V3) (FF : FamilyField) : FamilyField :=
  fun p => if p.x = q.x ∧ p.y = q.y ∧ p.z = q.z then (FF p).map knockCtx else FF p

/-- 3. Every context at every point knocked. -/
def knockEveryPoint (FF : FamilyField) : FamilyField := fun p => (FF p).map knockCtx

/-- 4. `knockAtPoint` taken at each point of the list in turn. -/
def knockOnList (L : List V3) (FF : FamilyField) : FamilyField := L.foldr knockAtPoint FF

/-- 5. The field of families moved along the grid by the whole point `d`. -/
def moveBy (d : V3) (FF : FamilyField) : FamilyField := fun p => FF ⟨p.x - d.x, p.y - d.y, p.z - d.z⟩

/-- 6. The number of the tally of the families at each point. -/
def numField (FF : FamilyField) : V3 → Num4 := fun p => APFSib.UnitWays.numT (tallyOf (FF p))

end APFOne.OnePointKnock
