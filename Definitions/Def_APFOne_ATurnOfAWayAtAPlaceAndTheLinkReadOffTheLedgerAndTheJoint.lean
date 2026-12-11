/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_ATurnOfAWayAtAPlaceAndTheLinkReadOffTheLedgerAndTheJoint
title: In the one world: a turn of a way at a place, acting on the joint field only; the joint at a place; the tie recorded on the ledger; a mark of the pair that is definite; and the link read off the ledger's tie and the joint's mark
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 05:41 Pacific: "We can derive those", of calls 29 and 30 of this seat's pass 227
 (read the ledger's tie record as the pair through a link; make links part of the one world). A direction:
 derive, not rule. Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld (St: a grid
 state, that is records and a joint field, and a state of the marks). Def_APFOne_TheDistinctionsOfTheOneWorld
 (every distinction reads the grid's records or the marks). Def_APFOne_TheTieWithLinksAWayTurnedOverAndThePairReadThroughALink
 (turnFirst, turnSecond).
status: SUPPLIED definitions on the one world's own states. Nothing is added to the one world: the turn is a
 map of its states, and the link is read off two things the one world already holds, the ledger's record of
 the tie and the joint's mark of the pair. A turn is not a word of the one world; that it is a move no
 distinction sees is a theorem (statement 1 of the theorem file).
statement: in words.
 1. turnWayAt w p: the way w at place p turned over in every joint it is part of; records and marks untouched.
 2. jointAt p: the joint of the two ways at place p.
 3. tieRecorded c p u: the ledger keeps the tie's record at place p in context c on side u.
 4. MarkDefinite m J: of the mark of the pair, side m can be gained and the other cannot.
 5. LinkHeld c p l: the ledger keeps the tie at (c, p) on one side u and not the other, the joint's mark at p
    is definite at m, and l is whether u and m differ.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17). Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheDistinctionsOfTheOneWorld
import Definitions.Def_APFOne_TheTieWithLinksAWayTurnedOverAndThePairReadThroughALink

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.TheLink

open APFPaper6.TwoWays APFOne.TheRing

/-- 1. The way `w` (true: the first) at place `p` turned over in every joint it is part of. -/
def turnWayAt {g : Ctx} (w : Bool) (p : V3) (x : St g) : St g :=
  ((x.1.1, fun p' q =>
      if w then (if p' = p then APFOne.TheRing.turnFirst (x.1.2 p' q) else x.1.2 p' q)
      else (if q = p then APFOne.TheRing.turnSecond (x.1.2 p' q) else x.1.2 p' q)), x.2)

/-- 2. The joint of the two ways at place `p`. -/
def jointAt {g : Ctx} (p : V3) (x : St g) : Joint2 := x.1.2 p p

/-- 3. The ledger keeps the tie's record at place `p` in context `c` on side `u` (true: alike). -/
def tieRecorded {g : Ctx} (c : GCtx) (p : V3) (u : Bool) (x : St g) : Prop :=
  x.1.1 (APFPaper6.TiedGrid.pairRec c p u) = true

/-- 4. Of the mark of the pair, side `m` can be gained and the other cannot. -/
def MarkDefinite (m : Bool) (J : Joint2) : Prop :=
  APFPaper6.TwoWaysGrid.pairOpen m J ∧ ¬ APFPaper6.TwoWaysGrid.pairOpen (!m) J

/-- 5. The link at `(c, p)` is held at `l`: the ledger's tie against the joint's mark. -/
def LinkHeld {g : Ctx} (c : GCtx) (p : V3) (l : Bool) (x : St g) : Prop :=
  ∃ u m : Bool, tieRecorded c p u x ∧ ¬ tieRecorded c p (!u) x ∧ MarkDefinite m (jointAt p x) ∧
    l = xor u m

end APFOne.TheLink
