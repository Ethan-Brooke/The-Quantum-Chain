/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_TheHeadingTurnBackThePairTurnedWithOppositeSensesAndTheSecondHalfTurn
title: The heading turn back; the pair turned with opposite senses; and a second half turn, about an axis square to
 the first
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 04:27: "Yes, then let's try to break this", of Closet bc59a30 (the half-twisted
 band).
status: SUPPLIED definitions, this seat's. Nothing is derived from the inputs.
statement: in words.
 1. headTurnBack q: the heading turn the other way, (u, v) to (v, -u); it undoes headTurn.
 2. rigidOpposite c: the pair moved as in rigidHalfTurn, but the second copy's frame turned the other way: the two
    copies turned with opposite senses, as a copy and its mirror would be.
 3. otherHalfTurn q: the half turn (u, v) to (-i u, i v), written on a way's number. Read by hand as a half turn
    about an axis square to J's; with J it generates the quaternion units.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoCopiesAtTheEndsOfAHalfTwistedBandAndTheBandRotatedOntoItself
import Definitions.Def_APFSib_AMoveMadeAlikeOnBothWaysAndAWordOfSuchMoves

set_option autoImplicit false

namespace APFSib.BreakingTheBand

open APFPaper6.TurnRule3 APFSib.Exclusion

/-- 1. The heading turn the other way. -/
def headTurnBack (q : Num4) : Num4 := ⟨q.y, q.z, -q.r, -q.x⟩

/-- 2. The pair moved as one body, the second copy's frame turned the other way. -/
def rigidOpposite {P : Type} (c : (P × Num4) × (P × Num4)) : (P × Num4) × (P × Num4) :=
  ((c.2.1, headTurn c.1.2), (c.1.1, headTurnBack c.2.2))

/-- 3. The half turn (u, v) to (-i u, i v). -/
def otherHalfTurn (q : Num4) : Num4 := ⟨q.x, -q.r, -q.z, q.y⟩

end APFSib.BreakingTheBand
