/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_TheLedgerForSignedReceiverTests
title: Ledger in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Ledger161.lean and its original source and build records.
statement: Both offers reach the same clock. Their ordered endpoints differ by two z cells.
-/
import Theorems.Thm_APFSeeker_the_word_statements_for_signed_receiver_tests

set_option autoImplicit false

namespace Seeker.Ledger161

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TicksBeforePair (site)

open Seeker.Word161

open Seeker.Ledger160 (seven)

/-- Both offers reach the same clock. Their ordered endpoints differ by two z cells. -/
def port (flipped : Bool) : V3 := ⟨4,-3,if flipped then -6 else -8⟩

def whole (k : Fin 2) (n : Nat) (p : V3) (side : Bool) :=
  (Word160.full .across k).append (response n p side)

noncomputable def paid (n : Nat) (p : V3) (side : Bool) : Finset (Rec gTwo) :=
  insert (addr n p side) (seven .across)

end Seeker.Ledger161
