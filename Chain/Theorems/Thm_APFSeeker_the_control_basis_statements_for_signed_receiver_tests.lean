/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_control_basis_statements_for_signed_receiver_tests
title: Control basis in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, ControlBasis161.lean and its original source and build records.
statement: Establishes control basis results for signed receiver tests, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheControlBasisForSignedReceiverTests

set_option autoImplicit false

namespace Seeker.ControlBasis161

open APFOne.Quarter APFPaper6.TurnRule3 Seeker.Impulse161 Seeker.Basis161

theorem two : lowerGain false = (0,0) ∧ lowerGain true = (0,4) := by
  decide +kernel

end Seeker.ControlBasis161
