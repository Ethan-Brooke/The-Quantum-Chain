/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_control_statements_for_signed_receiver_tests
title: Control in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Control161.lean and its original source and build records.
statement: Establishes control results for signed receiver tests, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_calibration_statements_for_signed_receiver_tests
import Theorems.Thm_APFSeeker_the_control_basis_statements_for_signed_receiver_tests

set_option autoImplicit false

namespace Seeker.Control161

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid Seeker.Impulse161 Seeker.Response161

open Seeker.Basis161 (axes dst)

theorem guard (offer : Bool) (f : JField) :
    openFirstAt (dst offer) false
      (runField ControlBasis161.link axes (madeFirstF (Word160.detector .across) false f)) ↔
    openFirstAt (Word160.detector .across) false f ∧ offer = true := by
  rw [openIff]
  apply and_congr_right
  intro _
  change ((ControlBasis161.lowerGain offer).1 ≠ 0 ∨ (ControlBasis161.lowerGain offer).2 ≠ 0) ↔ _
  obtain ⟨u,c⟩ := ControlBasis161.two
  cases offer <;> simp [u,c]

end Seeker.Control161
