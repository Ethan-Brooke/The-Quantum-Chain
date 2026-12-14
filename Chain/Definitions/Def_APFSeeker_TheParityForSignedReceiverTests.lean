/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_TheParityForSignedReceiverTests
title: Parity in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Parity161.lean and its original source and build records.
statement: Defines parity data for signed receiver tests, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_clock_statements_for_signed_receiver_tests

set_option autoImplicit false

namespace Seeker.Parity161

open APFOne APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWaysGrid APFSib.Links

open Seeker.Impulse161 (runField)

open Seeker.Native142 (combine zeroCombine)

def inRow (j : ℤ) (f : JField) : Prop := ∀ p q, p.y % 2 ≠ j % 2 → f p q = zeroJ

def lastRow : List (Fin 3) → ℤ → ℤ
  | [], j => j
  | k::ks, j => lastRow ks (if k=1 then j+1 else j)

end Seeker.Parity161
