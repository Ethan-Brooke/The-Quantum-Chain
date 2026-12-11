/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheTieWithLinksAWayTurnedOverAndThePairReadThroughALink
title: The ring brought to the one world's tie: a way turned over, the tie with two links between its two ways, a turn at a way that turns that way over and both links, and the pair's mark read through a link
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 05:31 Pacific: "Let's bring in the ring". A direction. No ruling.
 Def_APFPaper6_TwoWaysAtAPlace (actFirst, actSecond, firstOpen, secondOpen). Def_APFPaper6_TheMarkOfThePair
 (gainPair, pairOpen). Def_APFB06_LocalTurnsOnARingAndASquareOfReadingsOfAPair (the ring).
 Sib's finding in ledger version 9, that on the ledger the tie is a record of its own.
status: SUPPLIED definitions. The turn of one way over is the one world's own operation on a joint
 (actFirst or actSecond with the two headings exchanged). The links are NOT in the one world: they are
 added here, two values between the tie's two ways, so that the ring can stand at the tie. That the pair's
 mark read through a link is what a record of the relation should keep is a reading open to the author
 (call 29 of this seat's note of pass 227).
statement: in words.
 1. turnFirst and turnSecond turn one way over: its two headings exchanged.
 2. Linked: a joint with two links between its two ways.
 3. turnAt w turns way w over and both links.
 4. stringOpen k u: the side u of the pair's mark read through link k can be gained.
 5. loopOf: whether the two links differ.
 6. wayOpen w s: way w can gain side s.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17). Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFPaper6_TheMarkOfThePair

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.TheRing

open APFPaper6.TwoWays

/-- 1. The first way turned over: its heading with the axis goes to against, and against to with. -/
def turnFirst (J : Joint2) : Joint2 := actFirst ⟨0, 0, 1, 0⟩ ⟨1, 0, 0, 0⟩ J

/-- The second way turned over. -/
def turnSecond (J : Joint2) : Joint2 := actSecond ⟨0, 0, 1, 0⟩ ⟨1, 0, 0, 0⟩ J

/-- 2. A joint with two links between its two ways. -/
abbrev Linked : Type := Joint2 × (Fin 2 → Bool)

/-- 3. A turn at way `w` (true: the first): that way turned over, and both links with it. -/
def turnAt (w : Bool) (E : Linked) : Linked :=
  (if w then turnFirst E.1 else turnSecond E.1, fun k => !E.2 k)

/-- 4. The side `u` (true: alike) of the pair's mark read through link `k` can be gained. -/
def stringOpen (k : Fin 2) (u : Bool) (E : Linked) : Prop :=
  APFPaper6.TwoWaysGrid.pairOpen (xor u (E.2 k)) E.1

/-- 5. Whether the two links differ. -/
def loopOf (E : Linked) : Bool := xor (E.2 0) (E.2 1)

/-- 6. Way `w` can gain side `s`. -/
def wayOpen (w : Bool) (s : Bool) (E : Linked) : Prop :=
  if w then firstOpen s E.1 else secondOpen s E.1

end APFOne.TheRing
