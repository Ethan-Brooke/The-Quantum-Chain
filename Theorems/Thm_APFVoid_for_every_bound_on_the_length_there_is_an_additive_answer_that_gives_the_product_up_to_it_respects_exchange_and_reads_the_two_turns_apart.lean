/-
name: APFVoid_for_every_bound_on_the_length_there_is_an_additive_answer_that_gives_the_product_up_to_it_respects_exchange_and_reads_the_two_turns_apart
title: For every bound on the length there is an additive answer that gives the product up to it, respects exchange, and reads the two turns apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange the two members and then knock the first, Closet 8c27fc359, void/exchange-mates-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. boundedRecovery: for a bound N, equal answers on two lists no longer than N give equal products.
 2. scaledBoundary: the answer respects exchange, and does not read the reached pair alike.
note: So no fixed bound on the length is enough for shared, of the same packet. P10 stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheAnswerWithTheProductsRealPartTakenManyTimesOver
import Theorems.Thm_APFVoid_on_equal_sums_of_fewer_than_four_held_pairs_that_answer_still_gives_the_product_and_four_is_the_first_number_at_which_it_does_not
import Definitions.Def_APFVoid_TheSumOfAListOfHeldPairs

set_option autoImplicit false

namespace Astra.ExchangeMates316

open APFSib.JointSheets Seeker.Keep233

private theorem entryBound (l : List (Signs × Signs)) :
    -(l.length : ℤ) ≤ rawSum l 0 0 ∧ rawSum l 0 0 ≤ (l.length : ℤ) := by
  induction l with
  | nil => decide
  | cons p t ih =>
    rcases p with ⟨a,b⟩
    have h := (show ∀ a b : Signs, -1 ≤ rawPair a b 0 0 ∧ rawPair a b 0 0 ≤ 1 from by decide) a b
    simp only [rawSum,Matrix.add_apply,List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem boundedRecovery (N : ℕ) (l r : List (Signs × Signs)) (a : l.length≤N) (b : r.length≤N)
    (e : scaled (2*(N:ℤ)+1) (rawSum l)=scaled (2*(N:ℤ)+1) (rawSum r)) :
    productReading (rawSum l) = productReading (rawSum r) := by
  have k := congrArg Zsqrtd.re e
  have i := congrArg Zsqrtd.im e
  let u := (productReading (rawSum l)).re
  let v := (productReading (rawSum r)).re
  change (2*(N:ℤ)+1)*u+rawSum l 0 0 = (2*(N:ℤ)+1)*v+rawSum r 0 0 at k
  have bl := entryBound l
  have br := entryBound r
  have gap : 0 ≤ 2*(N:ℤ)+1 := by omega
  change (productReading (rawSum l)).im = (productReading (rawSum r)).im at i
  refine Zsqrtd.ext ?_ i
  change u=v
  rcases lt_trichotomy u v with lt|eq|gt
  · have q := mul_nonneg gap (show 0 ≤ v-u-1 from by omega)
    have h : rawSum l 0 0 - rawSum r 0 0 ≤ 2*(N:ℤ) := by omega
    nlinarith
  · exact eq
  · have q := mul_nonneg gap (show 0 ≤ u-v-1 from by omega)
    have h : rawSum r 0 0 - rawSum l 0 0 ≤ 2*(N:ℤ) := by omega
    nlinarith

theorem scaledBoundary (k : ℤ) :
    (∀ A, scaled k A.transpose = scaled k A) ∧
    scaled k (knockFirst sample) ≠ scaled k (knockFirst sample.transpose) := by
  constructor
  · intro A; apply Zsqrtd.ext <;> simp [scaled,productReading,Matrix.transpose_apply,add_comm]
  · intro e
    have q := congrArg Zsqrtd.re e
    change k*0+(-1) = k*0+1 at q
    omega

end Astra.ExchangeMates316
