/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_TheBothAdvanceEntryOfTheCommonCornerAndTheCrossedControl
title: The both-advance entry of the common corner, as the two integer parts of the joint's corner where both ways
 are on the heading with the axis; and the crossed control
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 03:13: "Yes", to Sib's question "Shall I test those three against the 'both
 advance' entry?": K1's table, oriented multiplicity and the kept-record sentence. Auditor 212: from an opposed
 joint, one outgoing same-heading entry of the actual two ticks vanishes iff the incoming joint is tied.
status: SUPPLIED definitions, this seat's. Nothing is derived from the inputs. Sib's nextJ (Closet f8b239d) is the
 common corner; a joint's first part holds the first way on the heading with the axis, and in each part the second
 way's side with the axis is in the first two coordinates (APFSib.Score, coords8).
statement: in words.
 1. bothAdvance J: the corner of nextJ J where both ways are on the heading with the axis, as its two integer parts.
 2. crossedControl: the joint (⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheJointLaidAlongTheNextAxisBothWaysRelayedTheCommonCorner

set_option autoImplicit false

namespace APFSib.TheBothAdvanceEntry

open APFSib.TheTieAlongTheAxes

/-- 1. The both-advance entry of the common corner. -/
def bothAdvance (J : APFPaper6.TwoWays.Joint2) : ℤ × ℤ := ((nextJ J).1.r, (nextJ J).1.x)

/-- 2. The crossed control. -/
def crossedControl : APFPaper6.TwoWays.Joint2 := (⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩)

end APFSib.TheBothAdvanceEntry
