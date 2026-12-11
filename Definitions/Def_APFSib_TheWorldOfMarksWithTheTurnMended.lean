/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_TheWorldOfMarksWithTheTurnMended
title: The world of marks with the turn mended: the builder's turn to the next axis with its last two parts
 turned over, the tick that uses it, that tick with maps on what crosses a step, the laying of a number on
 each of the three axes, and one round
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-05 20:47 Pacific: "Six works of marks first", read as: fix the
 world of marks first. A direction; not a ruling. This seat's file of 19:28 that day: the rule's record
 onto the third axis is the tick of the field with its last two parts turned over. Built on the builder's
 MarkWorld.relay, MarkGrid.behind and ahead, and TurnRule3.onFirstAxis as they stand; none is changed.
status: SUPPLIED definitions, of this seat's, beside the builder's world of marks and not in its place.
 Nothing is derived from the inputs.
statement: in words.
 1. relayM q: the builder's turn to the next axis with its last two parts turned over.
 2. tickM k ψ: the tick onto axis k with that turn: the first two parts of the turned number arrive from
    the place behind, the last two from the place ahead.
 3. tickMThrough k fwd bwd ψ: the same with maps on what crosses a step: fwd p on what arrives at p from
    behind, bwd p on what arrives from ahead.
 4. laidFirst q: the builder's laying of 19 November on the first axis.
 5. laidSecond q: on the heading with the second axis the first two parts as r, x, x, r; on the heading
    against it the last two as -y, -z, z, y.
 6. laidThird q: on the heading with the third axis the first two parts as r - x, r + x, x - r, r + x; on
    the heading against it the last two as -y - z, y - z, -y - z, z - y.
 7. roundM ψ: the ticks onto the second, the third and the first axis, then the product by two and two
    units from the near side.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here is the
 ledger's rule.
-/
import Definitions.Def_APFPaper6_MarksOnTheGrid
import Definitions.Def_APFPaper6_OneAxisRule

set_option autoImplicit false

namespace APFSib.MendedMarks

open APFPaper6.TurnRule3 APFPaper6.MarkGrid

/-- 1. The turn to the next axis, mended: the builder's turn with its last two parts turned over. -/
def relayM (q : Num4) : Num4 := ⟨q.r - q.z, q.x + q.y, -(q.r + q.z), -(q.x - q.y)⟩

/-- 2. The tick onto axis `k` with the mended turn. -/
def tickM (k : Fin 3) (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  ⟨(relayM (ψ (behind k p))).r, (relayM (ψ (behind k p))).x,
    (relayM (ψ (ahead k p))).y, (relayM (ψ (ahead k p))).z⟩

/-- 3. The mended tick with maps on what crosses a step. -/
def tickMThrough (k : Fin 3) (fwd bwd : V3 → Num4 → Num4) (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  ⟨(fwd p (relayM (ψ (behind k p)))).r, (fwd p (relayM (ψ (behind k p)))).x,
    (bwd p (relayM (ψ (ahead k p)))).y, (bwd p (relayM (ψ (ahead k p)))).z⟩

/-- 4. A number laid on the first axis: the builder's laying of 19 November. -/
def laidFirst (q : Num4) : Headings6 := onFirstAxis q.r q.x q.y q.z

/-- 5. A number laid on the second axis. -/
def laidSecond (q : Num4) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨q.r, q.x, q.x, q.r⟩, ⟨-q.y, -q.z, q.z, q.y⟩, ⟨0, 0, 0, 0⟩,
    ⟨0, 0, 0, 0⟩⟩

/-- 6. A number laid on the third axis. -/
def laidThird (q : Num4) : Headings6 :=
  ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩,
    ⟨q.r - q.x, q.r + q.x, q.x - q.r, q.r + q.x⟩, ⟨-q.y - q.z, q.y - q.z, -q.y - q.z, q.z - q.y⟩⟩

/-- 7. One round of the mended world. -/
def roundM (ψ : V3 → Num4) : V3 → Num4 := fun p =>
  qmul ⟨2, 2, 0, 0⟩ (tickM 0 (tickM 2 (tickM 1 ψ)) p)

end APFSib.MendedMarks
