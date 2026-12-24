/-
name: APFVoid_WhichOfTheTwoAxesHasTheLitHeading
title: Which of the two axes has the lit heading
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 axisBit: whether the lit heading is one of the last two.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheTwoMiddleHistoriesAndAReadingThatTheExchangeBlindDeliveryAllows
import Theorems.Thm_APFVoid_a_bit_held_at_both_middle_histories_along_one_knock_of_either_member_and_read_from_the_exchange_blind_delivery_does_not_tell_them_apart

set_option autoImplicit false

namespace Astra.HeldCross316

open Astra.CommonRead316

/-- Which of the two axes contains the lit signed heading. -/
def axisBit (a : Setting) := decide (2 ≤ (lamp a).val)

end Astra.HeldCross316
