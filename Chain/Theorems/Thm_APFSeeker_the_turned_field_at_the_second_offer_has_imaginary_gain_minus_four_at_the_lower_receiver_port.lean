/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_turned_field_at_the_second_offer_has_imaginary_gain_minus_four_at_the_lower_receiver_port
title: Lower-port gain for one signed receiver setting
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Basis161.four, separated under Builder 377.
statement: The turned field at the second offer has imaginary gain minus four.
-/
import Definitions.Def_APFSeeker_TheBasisForSignedReceiverTests

set_option autoImplicit false

namespace Seeker.Basis161

theorem turnedSecond : lowerGain true true = (0,-4) := by
  decide +kernel

end Seeker.Basis161
