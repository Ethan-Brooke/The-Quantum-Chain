/-
name: APFVoid_TheSumOfAListOfHeldPairs
title: The sum of a list of held pairs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange the two members and then knock the first, Closet 8c27fc359, void/exchange-mates-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 rawSum: the arrays of a list of held pairs, added. bounded: what every such sum keeps modulo four, and how large it can be.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheAnswerThatIsTheProductWithTheTopLeftEntryAdded
import Theorems.Thm_APFVoid_one_additive_whole_number_answer_respects_exchange_and_tells_single_pairs_as_the_keeper_does_and_yet_loses_a_product_on_four_terms

set_option autoImplicit false

namespace Astra.ExchangeMates316

open APFSib.JointSheets Seeker.Keep233

def rawSum : List (Signs × Signs) → JointM
  | [] => 0
  | (a,b)::tail => rawPair a b + rawSum tail

def bounded (A : JointM) (n : ℤ) :=
  (A 0 0 - A 1 1 + A 0 1 + A 1 0 - 2*n) % 4 = 0 ∧ -n ≤ A 1 1 ∧ A 1 1 ≤ n

end Astra.ExchangeMates316
