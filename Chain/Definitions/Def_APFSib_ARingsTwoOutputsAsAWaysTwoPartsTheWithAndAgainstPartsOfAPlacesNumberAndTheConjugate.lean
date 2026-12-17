/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-16; not gated, not reviewed)
name: APFSib_ARingsTwoOutputsAsAWaysTwoPartsTheWithAndAgainstPartsOfAPlacesNumberAndTheConjugate
title: A ring's two outputs as a way's two parts; the with and against parts of a place's number; and the conjugate
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 00:01 Pacific: "deriv the connection from our current tree".
status: SUPPLIED (definitions only).
statement: ringWay x y: the number of a way whose two parts are the ring's two outputs read as whole numbers, x on
 the heading with the axis and y on the heading against it (call 1, counted under call 8 in BASIS 58; Sib 514,
 statement 11). withPart q: the part on the heading with the axis, as two whole numbers (r, x). againstPart q: the
 part on the heading against it, (y, z). conjG z: a Gaussian number of two whole parts with its second part turned
 over.
note: These only name pieces of the tree's own number of a way (Num4) and its tick (tickField). No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TurnRule3

set_option autoImplicit false

namespace APFSib.Connection

open APFPaper6.TurnRule3

/-- A way whose two parts are a ring's two outputs: `x` with the axis, `y` against it. -/
def ringWay (x y : ℤ) : Num4 := ⟨x, 0, y, 0⟩

/-- The part on the heading with the axis. -/
def withPart (q : Num4) : ℤ × ℤ := (q.r, q.x)

/-- The part on the heading against the axis. -/
def againstPart (q : Num4) : ℤ × ℤ := (q.y, q.z)

/-- The conjugate: the second part turned over. -/
def conjG (z : ℤ × ℤ) : ℤ × ℤ := (z.1, -z.2)

end APFSib.Connection
