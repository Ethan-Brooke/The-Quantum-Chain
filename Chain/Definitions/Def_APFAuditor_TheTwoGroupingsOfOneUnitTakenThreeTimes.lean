/-
name: APFAuditor_TheTwoGroupingsOfOneUnitTakenThreeTimes
title: The two groupings of one unit taken three times
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (251, 253, 255, 256 and 257), Closet branches auditor/251 to auditor/257, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. L, R: one unit three times, grouped to the left and to the right. Agrees: both change alike under the common turn.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_WhatOneOccupantsTurnSaysOfAnothersARuleForTwoAndTheSameRulePutToThree
import Theorems.Thm_APFSib_one_liar_is_the_quarter_turn_and_one_rule_for_what_two_hold_put_to_three_is_the_same_way_round

set_option autoImplicit false

namespace Auditor251

open APFSib.Liar

variable (B : GaussianInt →+ GaussianInt →+ GaussianInt)

def L (z : GaussianInt) := B (B z z) z

def R (z : GaussianInt) := B z (B z z)

/-- Both groupings report the same response to the common turn.
Independent nonzero fixed gains on the two readings cancel. -/
def Agrees (z : GaussianInt) : Prop :=
  L B (i * z) * R B z = R B (i * z) * L B z

end Auditor251
