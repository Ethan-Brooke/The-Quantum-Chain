/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_TheLateLedgerForSignedReceiverTests
title: Late ledger in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, LateLedger161.lean and its original source and build records.
statement: Defines late ledger data for signed receiver tests, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_ledger_statements_for_signed_receiver_tests

set_option autoImplicit false

namespace Seeker.LateLedger161

open APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.TicksBeforePair (site)

open Seeker.Word161 (key addr terminal)

open Seeker.TrialField140 (liftRoom)

open Seeker.Word160 (detectorKey pickupKey)

def port (flipped : Bool) : V3 := ⟨6,-3,if flipped then -3 else -7⟩

end Seeker.LateLedger161
