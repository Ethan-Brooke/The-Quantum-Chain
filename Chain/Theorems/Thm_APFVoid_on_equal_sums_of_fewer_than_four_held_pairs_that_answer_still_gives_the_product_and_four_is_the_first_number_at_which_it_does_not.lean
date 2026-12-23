/-
name: APFVoid_on_equal_sums_of_fewer_than_four_held_pairs_that_answer_still_gives_the_product_and_four_is_the_first_number_at_which_it_does_not
title: On equal-length sums of fewer than four held pairs that answer still gives the product, and four is the first number at which it does not
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange the two members and then knock the first, Closet 8c27fc359, void/exchange-mates-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. belowFour: two sums of one length, under four, with one answer have one product.
 2. firstCollision: two sums of four with one answer and different products.
note: The sums are formal: no paid run that adds them is claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSumOfAListOfHeldPairs
import Theorems.Thm_APFVoid_one_additive_whole_number_answer_respects_exchange_and_tells_single_pairs_as_the_keeper_does_and_yet_loses_a_product_on_four_terms
import Definitions.Def_APFVoid_TheAnswerThatIsTheProductWithTheTopLeftEntryAdded

set_option autoImplicit false

namespace Astra.ExchangeMates316

open APFSib.JointSheets Seeker.Keep233

private theorem bounds (l : List (Signs × Signs)) : bounded (rawSum l) (l.length : ℤ) := by
  induction l with
  | nil => unfold bounded; decide
  | cons h tail ih =>
    rcases h with ⟨a,b⟩
    have unit := (show ∀ a b : Signs, bounded (rawPair a b) 1 from by unfold bounded; decide) a b
    unfold bounded at *
    simp only [rawSum,List.length_cons,Nat.cast_add,Nat.cast_one,Matrix.add_apply] at *
    omega

theorem belowFour (l r : List (Signs × Signs)) (sameLength : l.length=r.length)
    (short : l.length < 4) (equal : oneNumber (rawSum l)=oneNumber (rawSum r)) :
    productReading (rawSum l)=productReading (rawSum r) := by
  have a := bounds l
  have b := bounds r
  have re := congrArg Zsqrtd.re equal
  have im := congrArg Zsqrtd.im equal
  unfold bounded at a b
  apply Zsqrtd.ext <;> simp [oneNumber,productReading] at re im ⊢ <;> omega

theorem firstCollision :
    let l := [(rightSign,rightSign),(rightSign,rightSign),(rightSign,rightSign),(leftSign,leftSign)]
    let r := [(leftSign,oppositeSign),(leftSign,oppositeSign),(leftSign,rightSign),(leftSign,rightSign)]
    l.length = 4 ∧ r.length = 4 ∧ oneNumber (rawSum l) = oneNumber (rawSum r) ∧
      productReading (rawSum l) = ⟨0,-4⟩ ∧ productReading (rawSum r) = ⟨4,-4⟩ := by decide

end Astra.ExchangeMates316
