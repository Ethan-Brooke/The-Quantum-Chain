/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_ThePatchForSignedReceiverTests
title: Patch in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Patch161.lean and its original source and build records.
statement: Two independently prescribed signs in the reached receiver's row, on the uniform support. The first rectangle of the original trial stays fixed.
-/
import Theorems.Thm_APFSeeker_the_calibration_statements_for_signed_receiver_tests

set_option autoImplicit false

namespace Seeker.Patch161

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid Seeker.Impulse161 Seeker.Response161

open Seeker.Basis161 (axes dst)

def sign (negative : Bool) : ZMod 4 := if negative then 3 else 1

/-- Two independently prescribed signs in the reached receiver's row, on the
uniform support. The first rectangle of the original trial stays fixed. -/
def pattern (reference target : Bool) (x y : ℤ) : ZMod 4 :=
  if x = 2 ∧ y = -4 then sign reference
  else if x = 4 ∧ y = -4 then sign target
  else Global143.pattern false x y

def link (reference target : Bool) := Patterns139.links (pattern reference target)

def lowerGain (reference target offer : Bool) : ℤ × ℤ :=
  let a := response (Word160.detector .across) (link reference target) axes (dst offer)
  (a.y,a.z)

end Seeker.Patch161
