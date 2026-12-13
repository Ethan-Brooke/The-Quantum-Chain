/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_basis_statements_for_signed_receiver_tests
title: Basis in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Basis161.lean and its original source and build records.
statement: Exact complex gain in the lower port for each fixed initial table and offer.
-/
import Theorems.Thm_APFSeeker_the_flat_field_at_the_first_offer_has_real_gain_minus_two_at_the_lower_receiver_port
import Theorems.Thm_APFSeeker_the_turned_field_at_the_first_offer_has_zero_gain_at_the_lower_receiver_port
import Theorems.Thm_APFSeeker_the_flat_field_at_the_second_offer_has_zero_gain_at_the_lower_receiver_port
import Theorems.Thm_APFSeeker_the_turned_field_at_the_second_offer_has_imaginary_gain_minus_four_at_the_lower_receiver_port

set_option autoImplicit false

namespace Seeker.Basis161

open APFOne.Quarter APFPaper6.TurnRule3 Seeker.Impulse161

/-- Exact complex gain in the lower port for each fixed initial table and offer. -/
theorem four :
    lowerGain false false = (-2,0) ∧ lowerGain true false = (0,0) ∧
    lowerGain false true = (0,0) ∧ lowerGain true true = (0,-4) := by
  exact ⟨flatFirst, turnedFirst, flatSecond, turnedSecond⟩

end Seeker.Basis161
