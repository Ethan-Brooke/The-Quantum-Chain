/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-13; research for the tree under record 196)
name: APFSib_OneWayOfTheTiedGridMovedAloneARecordAndAStateWithOneWayMovedOnePlaceAndTheOtherWayAndThePairLeft
title: One way of the tied grid moved alone: a record and a state with one way moved one place, and the other way
 and the pair left where they are
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 21:51: "Grid" (the grid work left by packet 34: one way moved alone, and a
 joint held at more than one pair of places). Used: the tied grid (APFPaper6.TiedGrid: Rc, St); this packet's
 thirty-third definition file (movePlace). Basis line: built against master 76b2c9b, BASIS 58; no counted end
 imports it.
status: SUPPLIED definitions; nothing here is an input or a claim.
statement: moveRcOne (a record of the way moved, carried with its place; a record of the other way, or of the pair,
 as it is), moveStOne (a state of the tied grid with one way moved one place: the joint field moved in that way's
 place only, the other way's place and the records of the other way and of the pair left). The way is named by the
 tied grid's own Bool: true the first way, false the second.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ThePlaceMovedOneAlongAnAxisAStateOfTheGridWorldMovedOnePlaceAndAFragmentAndAWordMovedWithIt
import Definitions.Def_APFPaper6_TheTieAsAWord

set_option autoImplicit false

namespace APFSib.MobiusOccupant.OneWayMoved

open APFPaper6.TurnRule3 APFSib.MobiusOccupant.MovedGrid

/-- 1. A record of the tied grid with way `v` moved: that way's records carried with their place; the other way's,
and the pair's, as they are. -/
def moveRcOne (v : Bool) (h : Fin 3 × Bool) : APFPaper6.TiedGrid.Rc → APFPaper6.TiedGrid.Rc
  | Sum.inl r => if r.1 = v then Sum.inl (r.1, movePlace h r.2.1, r.2.2.1, r.2.2.2) else Sum.inl r
  | Sum.inr r => Sum.inr r

/-- 2. A state of the tied grid with way `v` moved one place: the joint field moved in that way's place only. -/
def moveStOne (v : Bool) (h : Fin 3 × Bool) (x : APFPaper6.TiedGrid.St) : APFPaper6.TiedGrid.St :=
  (fun r => x.1 (moveRcOne v (h.1, !h.2) r),
    fun p q => x.2 (if v then movePlace (h.1, !h.2) p else p) (if v then q else movePlace (h.1, !h.2) q))

end APFSib.MobiusOccupant.OneWayMoved
