/-
name: APFVoid_TheTwoMiddleHistoriesAndAReadingThatTheExchangeBlindDeliveryAllows
title: The two middle histories, and a reading that the exchange-blind delivery allows
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 east, west: the two settings after the first knock, from a pair and from it changed over. OnDelivery: a reading fixed by the exchange-blind one.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_HeldOnADistinctionRelativeToTheOccupantsRecords
import Theorems.Thm_APFVoid_two_exchange_blind_readers_that_agree_across_a_knock_read_a_label_of_the_product_and_one_word_for_both_times_can_tell_nothing

set_option autoImplicit false

namespace Astra.HeldCross316

open LawsOfForm APFSib.Basement Astra.CommonRead316

open Astra.ExchangeMates316 (leftSign rightSign)

def east : Setting := move false (leftSign, rightSign)

def west : Setting := move false (rightSign, leftSign)

/-- Read a distinction that is available at the enhanced, exchange-blind delivery. -/
def OnDelivery {Y : Type*} (F : Setting → Y) :=
  ∀ a b, key a = key b → F a = F b

end Astra.HeldCross316
