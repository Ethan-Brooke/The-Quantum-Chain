/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_TheBasisForSignedReceiverTests
title: Basis in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Basis161.lean and its original source and build records.
statement: Defines basis data for signed receiver tests, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_impulse_statements_for_signed_receiver_tests

set_option autoImplicit false

namespace Seeker.Basis161

open APFOne.Quarter APFPaper6.TurnRule3 Seeker.Impulse161

def link : Bool → LinksQ
  | false => Patterns139.links (Global143.pattern false)
  | true => Patterns139.links (Tube143.pattern true)

def axes : List (Fin 3) := [2,0,1,2,0,1,2,0,1,2,0,1]

def dst : Bool → V3
  | false => ⟨4,-3,-8⟩
  | true => ⟨4,-3,-6⟩

def lowerGain (flipped offer : Bool) : ℤ × ℤ :=
  let a := response (Word160.detector .across) (link flipped) axes (dst offer)
  (a.y,a.z)

end Seeker.Basis161
