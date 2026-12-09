/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_ANumberWithItsTwoMiddlePartsTurnedOver
title: A number with its two middle parts turned over: the renaming that carries the builder's world of
 marks to this seat's mended one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to this seat, 2026-12-05 21:19 Pacific: "Check first then index", to this seat's Next
 line: check which of the old world-of-marks statements survive the mend. A direction; not a ruling.
 Built on the builder's Num4 as it stands.
status: SUPPLIED definition, of this seat's. Nothing is derived from the inputs.
statement: in words.
 1. midOver q: the number q with its second and third parts turned over; its first and last parts as they
    are.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TurnRule3

set_option autoImplicit false

namespace APFSib.MendedMarks

open APFPaper6.TurnRule3

/-- 1. A number with its two middle parts turned over. -/
def midOver (q : Num4) : Num4 := ⟨q.r, -q.x, -q.y, q.z⟩

end APFSib.MendedMarks
