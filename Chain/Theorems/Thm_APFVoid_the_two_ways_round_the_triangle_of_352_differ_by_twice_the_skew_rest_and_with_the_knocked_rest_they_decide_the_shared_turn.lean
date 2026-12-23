/-
name: APFVoid_the_two_ways_round_the_triangle_of_352_differ_by_twice_the_skew_rest_and_with_the_knocked_rest_they_decide_the_shared_turn
title: The two ways round the triangle of 352 differ by twice the skew rest, and with the knocked rest they decide the shared turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange and the cancellation it leaves, Closet de82b6d55, void/exchange-cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. triangleDifference: the Seeker's three contacts of 352, taken one way round and less the other way round, are twice the skew rest.
 2. triangleAndTurn: for an additive reading where only nought doubles to nought, the two members turn alike on every array just when both ways round the
    triangle read alike and the knocked skew rest reads nought.
note: Void: the triangle settles one of the two cancellations. The other is left. P10 stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_ThreeContactsTakenOneWayRoundATriangle
import Theorems.Thm_APFVoid_a_reading_that_respects_exchange_answers_one_of_the_two_rests_and_the_other_is_left_which_one_knock_of_the_first_member_makes
import Definitions.Def_APFVoid_AnArrayWithItsExchangeAddedAndTheSkewAndTheDiagonalRest

set_option autoImplicit false

namespace Astra.ExchangeCancel316

open APFSib.JointSheets Seeker.Meet317 Astra.Cancel316

-- Seeker 352's three directed contacts in aligned coordinates.

theorem triangleDifference :
    lap a352 b352 (-a352) - lap (-a352) b352 a352 = skewOffer + skewOffer := by decide

theorem triangleAndTurn {G : Type*} [AddCommGroup G] (R : JointM →+ G)
    (double : ∀ x : G, x+x=0 → x=0) :
    (∀ A, R (knockSecond A) = R (knockFirst A)) ↔
    R (lap a352 b352 (-a352)) = R (lap (-a352) b352 a352) ∧
    R (knockFirst skewOffer) = 0 := by
  have same : R (lap a352 b352 (-a352)) = R (lap (-a352) b352 a352) ↔ R skewOffer = 0 := by
    rw [← sub_eq_zero,← map_sub,triangleDifference,map_add]
    exact ⟨double _,fun h => by rw [h,zero_add]⟩
  rw [same,witness.2.2,← twoChecks R double]
  exact and_comm

end Astra.ExchangeCancel316
