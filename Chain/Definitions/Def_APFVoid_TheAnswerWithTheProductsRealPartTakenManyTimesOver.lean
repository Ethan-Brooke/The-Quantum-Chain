/-
name: APFVoid_TheAnswerWithTheProductsRealPartTakenManyTimesOver
title: The answer with the product's real part taken many times over
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange the two members and then knock the first, Closet 8c27fc359, void/exchange-mates-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 scaled: the product's real part taken k times with the top left entry added, and its other part as it is.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSumOfAListOfHeldPairs
import Theorems.Thm_APFVoid_on_equal_sums_of_fewer_than_four_held_pairs_that_answer_still_gives_the_product_and_four_is_the_first_number_at_which_it_does_not

set_option autoImplicit false

namespace Astra.ExchangeMates316

open APFSib.JointSheets Seeker.Keep233

def scaled (k : ℤ) : JointM →+ GaussianInt where
  toFun A := ⟨k*(productReading A).re + A 0 0,(productReading A).im⟩
  map_zero' := by apply Zsqrtd.ext <;> simp [productReading]
  map_add' A B := by apply Zsqrtd.ext <;> simp [productReading] <;> ring

end Astra.ExchangeMates316
