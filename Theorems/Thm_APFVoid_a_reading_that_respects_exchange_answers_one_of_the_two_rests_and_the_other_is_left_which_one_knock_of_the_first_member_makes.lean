/-
name: APFVoid_a_reading_that_respects_exchange_answers_one_of_the_two_rests_and_the_other_is_left_which_one_knock_of_the_first_member_makes
title: A reading that respects exchange answers one of the two rests, and the other is left, which one knock of the first member makes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange and the cancellation it leaves, Closet de82b6d55, void/exchange-cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For additive readings of the two members' whole-number array, where only nought doubles to nought.
 1. exchange, universal: such a reading respects exchange just when it reads the array with its exchange added.
 2. exchangeIff: exchange is respected just when the skew rest reads nought.
 3. afterExchange: with exchange respected, the two members turn alike for the reading just when the first member's knock of the skew rest reads nought.
 4. witness, residuals: that knock makes the diagonal rest, which the array with its exchange added does not lose.
note: Void: exchange accounts for one of the two cancellations of row 4257 and leaves the other. P10 stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_AnArrayWithItsExchangeAddedAndTheSkewAndTheDiagonalRest
import Theorems.Thm_APFVoid_one_reached_rest_alone_is_not_enough_and_where_doubling_does_not_cancel_even_all_of_them_are_not
import Theorems.Thm_APFVoid_a_second_fixed_wire_asks_whether_the_product_reading_of_the_rest_is_nought_and_after_it_the_two_sums_have_every_later_run_alike
import Definitions.Def_APFVoid_OneEntryOfAnArrayAsAnAdditiveReadingAndTheFirstEntryModuloTwo
import Definitions.Def_APFVoid_TheFormThatIsDrawnWhenTheProductReadingIsNoughtAndTheWireThatKeepsThatAnswer

set_option autoImplicit false

namespace Astra.ExchangeCancel316

open APFSib.JointSheets Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Astra.Cancel316

theorem witness : skewOffer = tile 0 2 ∧ diagOffer = tile 2 0 ∧
    knockFirst skewOffer = diagOffer := by decide

theorem exchange (A : JointM) : sym A.transpose = sym A := by
  simp [sym,add_comm]

theorem universal {G : Type*} [AddCommGroup G] (R : JointM →+ G)
    (swap : ∀ A, R A.transpose = R A) {M N : JointM}
    (e : sym M = sym N) : R M = R N := by
  let E : JointM := !![0,M 0 1 - N 0 1;0,0]
  have h0 := congrFun (congrFun e 0) 0
  have h1 := congrFun (congrFun e 0) 1
  have h2 := congrFun (congrFun e 1) 1
  have h : M-N = E-E.transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E,sym] at h0 h1 h2 ⊢ <;> omega
  have eq := congrArg R h
  rwa [map_sub,map_sub,swap,sub_self,sub_eq_zero] at eq

-- Literal exchange of the two input coordinates supplies exactly the skew check.

theorem exchangeIff {G : Type*} [AddCommGroup G] (R : JointM →+ G)
    (double : ∀ x : G, x+x=0 → x=0) :
    (∀ M, R M.transpose = R M) ↔ R skewOffer = 0 := by
  constructor
  · intro h
    have same : sym skewOffer = sym 0 := by decide
    simpa using universal R h same
  · intro h M
    have twice : skewOffer = tile 0 1 + tile 0 1 := by decide
    rw [twice,map_add] at h
    have unit := double _ h
    have delta : M.transpose - M = (M 1 0 - M 0 1) • tile 0 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [tile]
    apply sub_eq_zero.mp
    rw [← map_sub,delta,map_zsmul,unit,zsmul_zero]

theorem afterExchange {G : Type*} [AddCommGroup G] (R : JointM →+ G)
    (double : ∀ x : G, x+x=0 → x=0) (swap : ∀ M, R M.transpose = R M) :
    (∀ A, R (knockSecond A) = R (knockFirst A)) ↔ R (knockFirst skewOffer) = 0 := by
  have e := (exchangeIff R double).mp swap
  rw [← twoChecks R double,witness.2.2]
  change (R diagOffer=0 ∧ R skewOffer=0) ↔ R diagOffer=0
  exact ⟨And.left,fun h => ⟨h,e⟩⟩

theorem residuals : sym skewOffer = sym 0 ∧ sym diagOffer = tile 4 0 ∧
    sym (knockFirst (0 : JointM)) ≠ sym (knockFirst skewOffer) := by decide

end Astra.ExchangeCancel316
