/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheLedgerExchangeForRegisteredLocalActions
title: Ledger exchange in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, LedgerExchange146.lean and its original source and build records.
statement: Defines ledger exchange data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_native_exchange_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open APFOne.OccupiedFlight (charge)

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (keys)

open Seeker.TwoHomes145 (remote extra)

namespace Seeker.Exchange146

def rename : Rec gTwo → Rec gTwo
  | .inl k => .inl (keySwap k)
  | .inr m => .inr m

theorem renameTwice (r : Rec gTwo) : rename (rename r) = r := by
  cases r <;> simp [rename,twiceKey]

def embed : Rec gTwo ↪ Rec gTwo :=
  ⟨rename, Function.LeftInverse.injective (show Function.LeftInverse rename rename from renameTwice)⟩

end Seeker.Exchange146
