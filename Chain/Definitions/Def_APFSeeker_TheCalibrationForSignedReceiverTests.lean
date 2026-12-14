/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_TheCalibrationForSignedReceiverTests
title: Calibration in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Calibration161.lean and its original source and build records.
statement: Defines calibration data for signed receiver tests, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_response_statements_for_signed_receiver_tests
import Theorems.Thm_APFSeeker_the_basis_statements_for_signed_receiver_tests

set_option autoImplicit false

namespace Seeker.Calibration161

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid Seeker.Impulse161 Seeker.Response161

abbrev dst := Basis161.dst

abbrev link := Basis161.link

abbrev axes := Basis161.axes

end Seeker.Calibration161
