/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_TheClockForSignedReceiverTests
title: Clock in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Clock161.lean and its original source and build records.
statement: Defines clock data for signed receiver tests, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_input_statements_for_signed_receiver_tests
import Theorems.Thm_APFSeeker_the_impulse_statements_for_signed_receiver_tests

set_option autoImplicit false

namespace Seeker.Clock161

open APFOne APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFSib.Links

open Seeker.Trial142 (clock context tick reached)

open Seeker.Impulse161 (runField)

def axes : Nat → List (Fin 3)
  | 0 => []
  | n+1 => axes n ++ [clock n + 1]

end Seeker.Clock161
