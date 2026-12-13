/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_TheResponseForSignedReceiverTests
title: Response in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Response161.lean and its original source and build records.
statement: Defines response data for signed receiver tests, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_impulse_statements_for_signed_receiver_tests

set_option autoImplicit false

namespace Seeker.Response161

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWays APFPaper6.TwoWaysGrid

open Seeker.Impulse161 Seeker.Receiver142

def lit (side : Bool) (a : Num4) : Prop :=
  if side then a.r ≠ 0 ∨ a.x ≠ 0 else a.y ≠ 0 ∨ a.z ≠ 0

end Seeker.Response161
