/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_TheHeadingTurnOfAWayItsFullTurnOnTheFirstWayOfAJointAndTheJointNegated
title: The heading turn of a way, its full turn on the first way of a joint, and the joint negated
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 03:45: "You take exclusion", to Sib's question "Which do you want first: the
 designated-class route through P11 and B01, or the exclusion route through Paper 1 and the codebank's
 spin-statistics?". The heading turn is J of Sib 575 and Closet 2abcb5d (APFOccupant.TwoRings.turnHeadings, the
 two headings (u, v) to (-v, u)), here written on a way's number: its heading with the axis in r, x and against it
 in y, z.
status: SUPPLIED definitions, this seat's. Nothing is derived from the inputs. Sib 575 reads J, by hand, as a half
 turn of space about the axis square to the reading axis and the next; P8 is that reading's ground, and Auditor
 208 confirmed only the algebra.
statement: in words.
 1. headTurn q: the heading turn of a way's number, (u, v) to (-v, u).
 2. turnFirst J: the heading turn of the first way of a joint, the second way left as it was. A joint's first part
    holds the first way on the heading with the axis, its second part the first way against it.
 3. negJ J: the joint with every part negated.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheBothAdvanceEntryOfTheCommonCornerAndTheCrossedControl

set_option autoImplicit false

namespace APFSib.Exclusion

open APFPaper6.TurnRule3

/-- 1. The heading turn of a way's number. -/
def headTurn (q : Num4) : Num4 := ⟨-q.y, -q.z, q.r, q.x⟩

/-- 2. The heading turn of the first way of a joint. -/
def turnFirst (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  (⟨-J.2.r, -J.2.x, -J.2.y, -J.2.z⟩, J.1)

/-- 3. The joint negated. -/
def negJ (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  (⟨-J.1.r, -J.1.x, -J.1.y, -J.1.z⟩, ⟨-J.2.r, -J.2.x, -J.2.y, -J.2.z⟩)

end APFSib.Exclusion
