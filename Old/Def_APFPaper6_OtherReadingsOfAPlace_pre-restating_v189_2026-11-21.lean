/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_OtherReadingsOfAPlace
title: Other readings of the two-part number of a place as two components: along the next axis, with the two headings exchanged, with the sign on one heading changed; the moves of the K layer's mark space that go with them; and what a turn of the mark space is
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_PlaceAsCarrier (pass 81), whose header says the reading is this seat's choice;
 Def_APFPaper6_MarkAndMaking (pass 86) for the turn to the next axis;
 Def_APFPaper6_MarkWorldEightKindsMirrorAndWeights (pass 87) for the mirror image;
 Def_APFPaper5_K3_ThreeDirections and MarkOfHeld (the K layer, 2026-11-12 to 14). The world ledger's
 mismatch 2: "Still to do: show another choice is a turn of the mark space." The author's word of
 2026-11-20 00:09 HST: "We are on the right path. Let's continue."
status: SUPPLIED. Names for readings and for moves of the mark space. IsTurnOfMarkSpace is this seat's
 wording of a turn: it keeps the product of two directions and it keeps the hand, said by the cross
 product. Nothing on file defines a turn of the mark space; this is a definition offered, not a ruling.
statement: heldOfNum q is the pass 81 reading of a number. exchangeHeadings, signOnOneHeading and
 reverseNum are other readings. thirdTurn, halfTurnAboutFirst, halfTurnAboutThird and reverseDir are
 moves of the mark space. IsTurnOfMarkSpace T says T keeps the product and the cross product.
-/
import Definitions.Def_APFPaper6_PlaceAsCarrier
import Definitions.Def_APFPaper6_MarkWorldEightKindsMirrorAndWeights

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

/-- The two-part number of a place as two held components of the K layer: the reading of pass 81. -/
def heldOfNum (q : Num4) : APFPaper5.K3.Held2 := heldOf q.r q.x q.y q.z

/-- The reading with the two headings of the mark exchanged. -/
def exchangeHeadings (q : Num4) : Num4 := ⟨q.y, q.z, q.r, q.x⟩

/-- The reading with the sign of the part on one heading changed. -/
def signOnOneHeading (q : Num4) : Num4 := ⟨q.r, q.x, -q.y, -q.z⟩

/-- The reverse of a number. -/
def reverseNum (q : Num4) : Num4 := ⟨-q.r, -q.x, -q.y, -q.z⟩

/-- A third of a turn of the mark space about the direction that leans equally on the three axes. -/
def thirdTurn (v : APFPaper5.K3.V3) : APFPaper5.K3.V3 := ⟨v.z, v.x, v.y⟩

/-- A half turn of the mark space about its first axis. -/
def halfTurnAboutFirst (v : APFPaper5.K3.V3) : APFPaper5.K3.V3 := ⟨v.x, -v.y, -v.z⟩

/-- A half turn of the mark space about its third axis. -/
def halfTurnAboutThird (v : APFPaper5.K3.V3) : APFPaper5.K3.V3 := ⟨-v.x, -v.y, v.z⟩

/-- Every direction of the mark space reversed. -/
def reverseDir (v : APFPaper5.K3.V3) : APFPaper5.K3.V3 := ⟨-v.x, -v.y, -v.z⟩

/-- A turn of the mark space: it keeps the product of two directions, and it keeps the hand. -/
def IsTurnOfMarkSpace (T : APFPaper5.K3.V3 → APFPaper5.K3.V3) : Prop :=
  (∀ u v : APFPaper5.K3.V3, APFPaper5.K3.dot3 (T u) (T v) = APFPaper5.K3.dot3 u v) ∧
    (∀ u v : APFPaper5.K3.V3, T (APFPaper5.K3.cross3 u v) = APFPaper5.K3.cross3 (T u) (T v))

end APFPaper6.MarkWorld
