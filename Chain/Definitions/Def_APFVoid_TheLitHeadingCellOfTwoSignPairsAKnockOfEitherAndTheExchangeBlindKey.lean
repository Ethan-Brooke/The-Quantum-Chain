/-
name: APFVoid_TheLitHeadingCellOfTwoSignPairsAKnockOfEitherAndTheExchangeBlindKey
title: The lit heading cell of two sign pairs, a knock of either, and the exchange-blind key
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 Setting: two sign pairs. lamp: which heading cell is lit. move: a knock of either. array: the raw array. key: the exchange-blind reading of it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheCountsOfKnocksForASecondKnockOfTheSameMemberOrOfTheOther
import Theorems.Thm_APFVoid_on_the_original_launches_the_four_later_cuts_of_the_two_exchanged_histories_have_one_paid_future_so_no_word_back_restores_the_earlier_test

set_option autoImplicit false

namespace Astra.CommonRead316

open APFSib.JointSheets Seeker.Keep233 Astra.ExchangeMates316

open Astra.KnockAfterKeeper316

abbrev Setting := Signs × Signs

/-- Index of the lit heading cell of the *enhanced* keeper. -/
def lamp (s : Setting) : Fin 4 :=
  if bit true s.1 s.2 0 then 0 else if bit true s.1 s.2 1 then 1 else
  if bit true s.1 s.2 2 then 2 else 3

def move (second : Bool) (s : Setting) : Setting :=
  if second then (s.1, spin s.2) else (spin s.1, s.2)

def array (s : Setting) := rawPair s.1 s.2

def key (s : Setting) := oneNumber (array s)

end Astra.CommonRead316
