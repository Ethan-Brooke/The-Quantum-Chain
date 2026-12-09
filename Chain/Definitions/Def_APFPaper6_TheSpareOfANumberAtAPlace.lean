/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_TheSpareOfANumberAtAPlace
title: Data for a bound on a number at a place: its weight plus twice its first cross number, less twice its second cross number, and the same plus twice the second
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 18:56 HST, to this seat's question "Shall I test next whether every
 turn between is reached to a set fineness, against the other seat's continuity definition?": "yes".
 A direction; no ruling. (The definition that question names is this seat's own,
 Def_APFPaper5_K3_ContinuityAtResolution of 2026-11-14; the question was wrong to call it the other
 seat's.) Def_APFPaper6_TheRuleInWholeNumbersOnAList (pass 138). SUPPLIED by this seat: both
 definitions here.
consumes_inputs: none.
standing: SUPPLIED. Bare data. It meets no declared form. No definition on file is changed.
statement: for a number q with parts r, x, y, z, read as pass 133 reads it (two components, (r, x)
 and (y, -z)): its weight is the sum of the four squares; its first cross number is r y - x z; its
 second is x y + r z. spareLess q is the weight plus twice the first cross number less twice the
 second. sparePlus q is the weight plus twice the first plus twice the second.
not_claimed: that either is never below nothing. Nothing here is derived from the inputs.
-/
import Definitions.Def_APFPaper6_TheRuleInWholeNumbersOnAList

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- The weight plus twice the first cross number less twice the second. -/
def spareLess (q : Num4) : ℤ :=
  q.r * q.r + q.x * q.x + q.y * q.y + q.z * q.z + 2 * (q.r * q.y - q.x * q.z) -
    2 * (q.x * q.y + q.r * q.z)

/-- The weight plus twice the first cross number plus twice the second. -/
def sparePlus (q : Num4) : ℤ :=
  q.r * q.r + q.x * q.x + q.y * q.y + q.z * q.z + 2 * (q.r * q.y - q.x * q.z) +
    2 * (q.x * q.y + q.r * q.z)

end APFPaper6.TurnRule3
