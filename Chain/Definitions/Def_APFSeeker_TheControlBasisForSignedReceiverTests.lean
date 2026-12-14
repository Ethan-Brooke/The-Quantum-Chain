/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_TheControlBasisForSignedReceiverTests
title: Control basis in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, ControlBasis161.lean and its original source and build records.
statement: Defines control basis data for signed receiver tests, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_basis_statements_for_signed_receiver_tests

set_option autoImplicit false

namespace Seeker.ControlBasis161

open APFOne.Quarter APFPaper6.TurnRule3 Seeker.Impulse161 Seeker.Basis161

def pattern (x y : ℤ) : ZMod 4 :=
  if x=2 ∧ y= -4 then -1 else Global143.pattern false x y

def link := Patterns139.links pattern

def lowerGain (offer : Bool) : ℤ × ℤ :=
  let a := response (Word160.detector .across) Seeker.ControlBasis161.link axes (dst offer)
  (a.y,a.z)

end Seeker.ControlBasis161
