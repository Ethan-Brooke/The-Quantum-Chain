/-
name: APFVoid_one_additive_whole_number_answer_respects_exchange_and_tells_single_pairs_as_the_keeper_does_and_yet_loses_a_product_on_four_terms
title: One additive whole-number answer respects exchange and tells single pairs as the keeper does, and yet loses a product on four terms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange the two members and then knock the first, Closet 8c27fc359, void/exchange-mates-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. symmetric: the answer respects exchange on every array.
 2. sameOnSingles: on one held pair it is alike just when the head and the sign are.
 3. failedAtSample: it does not read the reached pair alike, so it does not read the two turns alike.
 4. fourTerms: two sums of four held pairs have one answer and different products.
note: So exchange, adding up and the single-pair tests together do not give the shared turn. The sums are formal: no paid run that adds them is claimed. P10 stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheAnswerThatIsTheProductWithTheTopLeftEntryAdded
import Theorems.Thm_APFVoid_exchange_and_then_one_first_knock_leave_the_headings_alike_and_on_one_reached_pair_the_reading_is_alike_just_when_the_two_turns_are
import Definitions.Def_APFVoid_TheFirstMemberKnockedOrNotWhetherTheTwoTopSignsAgreeAndTheReachedPair

set_option autoImplicit false

namespace Astra.ExchangeMates316

open APFSib.JointSheets Seeker.Keep233

open Seeker.Meet317 (valNum)

open Astra.SumDetector316

theorem symmetric (A : JointM) : oneNumber A.transpose = oneNumber A := by
  apply Zsqrtd.ext <;> simp [oneNumber,productReading,Matrix.transpose_apply,add_comm]

theorem sameOnSingles : ∀ a b c d : Signs,
    oneNumber (rawPair a b) = oneNumber (rawPair c d) ↔
      fromSigns a b = fromSigns c d ∧ flag a b = flag c d := by decide

theorem failedAtSample : oneNumber (knockFirst sample) ≠ oneNumber (knockFirst sample.transpose) := by decide

theorem fourTerms :
    oneNumber fourLeft = oneNumber fourRight ∧
    productReading fourLeft = ⟨0,-4⟩ ∧ productReading fourRight = ⟨4,-4⟩ := by decide

end Astra.ExchangeMates316
