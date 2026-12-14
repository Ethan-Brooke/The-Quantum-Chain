/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_calibration_statements_for_signed_receiver_tests
title: Calibration in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Calibration161.lean and its original source and build records.
statement: Establishes calibration results for signed receiver tests, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheCalibrationForSignedReceiverTests

set_option autoImplicit false

namespace Seeker.Calibration161

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid Seeker.Impulse161 Seeker.Response161

private theorem gainIff (flipped offer : Bool) :
    lit false (response (Word160.detector .across) (link flipped) axes (dst offer)) ↔ offer = flipped := by
  change ((Basis161.lowerGain flipped offer).1 ≠ 0 ∨ (Basis161.lowerGain flipped offer).2 ≠ 0) ↔ _
  obtain ⟨a,b,c,d⟩ := Basis161.four
  cases flipped <;> cases offer <;> simp [a,b,c,d]

theorem guard (flipped offer : Bool) (f : JField) :
    openFirstAt (dst offer) false
      (runField (link flipped) axes (madeFirstF (Word160.detector .across) false f)) ↔
    openFirstAt (Word160.detector .across) false f ∧ offer = flipped := by
  rw [openIff,gainIff]

end Seeker.Calibration161
