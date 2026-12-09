/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_CZOnTwoOfTheFourNumbersTheOtherTwoLeftAsTheyWere
title: CZ on two of the four numbers, the other two left as they were
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 06:18 Pacific: "Proceed", to this seat's scoping of 2026-11-30 21:11 (the measurement
 clause on four numbers by a gate that spends one helper). Row 185's world of four numbers (side4).
status: DEFINITION.
statement:
 1. czOn u v: the diagonal map on the four numbers' corners that is minus one where numbers u and v are both at
    their second sides, and one elsewhere.
note: For u = 0 and v = 1 it is row 184's CZ on the carriers beside one on the helpers. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or
 any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheWorldOfTwoCarriersAndTwoHelpersWithMeetingsOfferedOnlyWhereTwoNumbersMeetAndTheCZResourceTree

set_option autoImplicit false

open Matrix APFSib.CZResource APFSib.ResWorld

namespace APFSib.OneHelper

/-- 1. CZ on numbers `u` and `v` of the four: minus one where both are at their second sides, one elsewhere. -/
def czOn (u v : Fin 4) : Matrix W4 W4 ℂ :=
  Matrix.diagonal fun w => if side4 u w = 1 ∧ side4 v w = 1 then -1 else 1

end APFSib.OneHelper
