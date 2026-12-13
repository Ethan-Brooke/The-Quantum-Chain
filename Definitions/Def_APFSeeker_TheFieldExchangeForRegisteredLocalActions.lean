/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheFieldExchangeForRegisteredLocalActions
title: Field exchange in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, FieldExchange146.lean and its original source and build records.
statement: Defines field exchange data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_identity_statements_for_service_at_two_homes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open APFPaper6.TwoWaysGrid

namespace Seeker.Exchange146

def flipField (f : JField) : JField := fun p q => swapJ (f q p)

end Seeker.Exchange146
