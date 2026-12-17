/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_TheJointLaidAlongTheNextAxisBothWaysRelayedTheCommonCorner
title: The joint laid along the next axis: both ways' numbers relayed, the common corner, said of any joint at a place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 12:01: "lets take this further before we reach out... keep pushing here", after
 this seat's P8 packet (Closet 2abcb5d) and its search for two rings at a place.
status: SUPPLIED definition, this seat's. nextJ takes a joint's two rows (the second way's number with the first way on
 the heading with the axis, and on the heading against it), lays each along the next axis by the one world's relay,
 and then lays the first way along the next axis: row 0 plus i times row 1, and row 0 minus i times row 1. That this
 is the common corner (both ways relayed) is a theorem of the companion file, for pairs and so for sums of pairs.
statement: nextJ.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TheMarkOfThePair

set_option autoImplicit false

namespace APFSib.TheTieAlongTheAxes

open APFPaper6.TurnRule3

/-- The joint laid along the next axis: both ways relayed. -/
def nextJ (J : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWays.Joint2 :=
  (⟨(APFPaper6.MarkWorld.relay J.1).r - (APFPaper6.MarkWorld.relay J.2).x,
    (APFPaper6.MarkWorld.relay J.1).x + (APFPaper6.MarkWorld.relay J.2).r,
    (APFPaper6.MarkWorld.relay J.1).y - (APFPaper6.MarkWorld.relay J.2).z,
    (APFPaper6.MarkWorld.relay J.1).z + (APFPaper6.MarkWorld.relay J.2).y⟩,
   ⟨(APFPaper6.MarkWorld.relay J.1).r + (APFPaper6.MarkWorld.relay J.2).x,
    (APFPaper6.MarkWorld.relay J.1).x - (APFPaper6.MarkWorld.relay J.2).r,
    (APFPaper6.MarkWorld.relay J.1).y + (APFPaper6.MarkWorld.relay J.2).z,
    (APFPaper6.MarkWorld.relay J.1).z - (APFPaper6.MarkWorld.relay J.2).y⟩)

end APFSib.TheTieAlongTheAxes
