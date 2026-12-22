/-
name: APFVoid_AnArrayWithItsExchangeAddedAndTheSkewAndTheDiagonalRest
title: An array with its exchange added, and the skew and the diagonal rest
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange and the cancellation it leaves, Closet de82b6d55, void/exchange-cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 sym: an array with its exchange added. skewOffer, diagOffer: the two rests, each one less the other of two native sums.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_OneEntryOfAnArrayAsAnAdditiveReadingAndTheFirstEntryModuloTwo
import Definitions.Def_APFVoid_TheFormThatIsDrawnWhenTheProductReadingIsNoughtAndTheWireThatKeepsThatAnswer
import Theorems.Thm_APFVoid_one_reached_rest_alone_is_not_enough_and_where_doubling_does_not_cancel_even_all_of_them_are_not
import Theorems.Thm_APFVoid_a_second_fixed_wire_asks_whether_the_product_reading_of_the_rest_is_nought_and_after_it_the_two_sums_have_every_later_run_alike

set_option autoImplicit false

namespace Astra.ExchangeCancel316

open APFSib.JointSheets Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Astra.Cancel316

def sym (A : JointM) := A + A.transpose

def skewOffer := offerDiff (true,true) (true,true)

def diagOffer := offerDiff (true,true) (true,false)

end Astra.ExchangeCancel316
