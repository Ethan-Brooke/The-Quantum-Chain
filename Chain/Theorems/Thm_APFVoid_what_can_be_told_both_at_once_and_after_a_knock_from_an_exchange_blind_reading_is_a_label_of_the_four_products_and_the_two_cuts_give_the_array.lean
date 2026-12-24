/-
name: APFVoid_what_can_be_told_both_at_once_and_after_a_knock_from_an_exchange_blind_reading_is_a_label_of_the_four_products_and_the_two_cuts_give_the_array
title: What can be told both at once and after a knock from an exchange-blind reading is a label of the four products, and the two cuts give the array
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. lampIff, oldLamp: the lit cell says which of the four products it is, and after a knock of either member the old one is had from the new.
 2. twoCuts: two settings are alike at one of the two cuts, now or after a knock, exactly when their products are the same; alike at both, exactly when their arrays are.
 3. counts: four lit cells, six exchange-blind readings, eight arrays. commonFactor: any label fixed at each of the two cuts is a label of the lit cell.
note: A count on the sixteen settings. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheLitHeadingCellOfTwoSignPairsAKnockOfEitherAndTheExchangeBlindKey
import Theorems.Thm_APFVoid_on_the_original_launches_the_four_later_cuts_of_the_two_exchanged_histories_have_one_paid_future_so_no_word_back_restores_the_earlier_test
import Definitions.Def_APFVoid_TheCountsOfKnocksForASecondKnockOfTheSameMemberOrOfTheOther

set_option autoImplicit false

namespace Astra.CommonRead316

open APFSib.JointSheets Seeker.Keep233 Astra.ExchangeMates316

open Astra.KnockAfterKeeper316

theorem lampIff : ∀ a b : Setting,
    lamp a = lamp b ↔ productReading (array a) = productReading (array b) := by decide

theorem oldLamp : ∀ (i : Bool) (a : Setting), prev (lamp (move i a)) = lamp a := by decide

/-- The union of the two indistinguishability relations is already an
    equivalence. Their intersection recovers the entire raw array. -/
theorem twoCuts : ∀ (i : Bool) (a b : Setting),
    ((key a = key b ∨ key (move i a) = key (move i b)) ↔ lamp a = lamp b) ∧
    ((key a = key b ∧ key (move i a) = key (move i b)) ↔ array a = array b) := by
  decide +kernel

theorem counts :
    (Finset.univ.image lamp).card = 4 ∧ (Finset.univ.image key).card = 6 ∧
    (Finset.univ.image (fun s => (key s,key (move false s)))).card = 8 := by decide

/-- Any label an observer can infer independently at both cuts factors through
    the four native lamps. Nothing is required about how the two decoders work. -/
theorem commonFactor {Y : Type*} (F : Setting → Y) (i : Bool)
    (now : ∀ a b, key a = key b → F a = F b)
    (later : ∀ a b, key (move i a) = key (move i b) → F a = F b) :
    ∃ f : Fin 4 → Y, ∀ a, F a = f (lamp a) := by
  have all : ∀ j : Fin 4, ∃ a : Setting, lamp a = j := by decide
  choose rep eras using all
  refine ⟨fun j => F (rep j),fun a => ?_⟩
  rcases ((twoCuts i a (rep (lamp a))).1.mpr (eras _).symm) with h|h
  · exact now _ _ h
  · exact later _ _ h

end Astra.CommonRead316
