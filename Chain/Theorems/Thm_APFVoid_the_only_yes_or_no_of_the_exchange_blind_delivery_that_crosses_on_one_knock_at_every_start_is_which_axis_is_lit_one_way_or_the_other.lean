/-
name: APFVoid_the_only_yes_or_no_of_the_exchange_blind_delivery_that_crosses_on_one_knock_at_every_start_is_which_axis_is_lit_one_way_or_the_other
title: The only yes or no of the exchange-blind delivery that crosses on one knock at every start is which axis is lit, one way or the other
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 axisIff: on all sixteen settings, a yes or no of the exchange-blind reading crosses on a knock of some member at every start exactly when it is the axis bit or its reverse. Then a knock of either crosses it.
note: A count on the sixteen settings. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_WhichOfTheTwoAxesHasTheLitHeading
import Theorems.Thm_APFVoid_a_bit_held_at_both_middle_histories_along_one_knock_of_either_member_and_read_from_the_exchange_blind_delivery_does_not_tell_them_apart
import Definitions.Def_APFVoid_TheTwoMiddleHistoriesAndAReadingThatTheExchangeBlindDeliveryAllows

set_option autoImplicit false

namespace Astra.HeldCross316

open Astra.CommonRead316

/-- On all sixteen preparations the only exchange-blind Boolean distinctions
    that can cross on a single member at every start are the two choices of
    polarity of the axis bit. Both members then cross them. -/
theorem axisIff (F : Setting → Bool) :
    (OnDelivery F ∧ ∀ a, ∃ i, F (move i a) = !F a) ↔
    ∃ polarity : Bool, ∀ a, F a = (polarity != axisBit a) := by
  constructor
  · rintro ⟨obs,one⟩
    have inj : Function.Injective Bool.not := fun a b h => by simpa using congrArg Bool.not h
    obtain ⟨⟨f,h⟩,both⟩ := bothMembers F obs Bool.not inj one
    have entries : f = ![f 0, f 1, f 2, f 3] := by funext j; fin_cases j <;> rfl
    have turns (a : Setting) : f (lamp (move false a)) = !f (lamp a) := by
      simpa only [h] using both a false
    have four : ∀ p q r s : Bool,
        (∀ a : Setting, (![p,q,r,s] : Fin 4 → Bool) (lamp (move false a)) =
          !((![p,q,r,s] : Fin 4 → Bool) (lamp a))) →
        ∀ j : Fin 4, (![p,q,r,s] : Fin 4 → Bool) j = (p != decide (2 ≤ j.val)) := by
      decide +kernel
    have table := four (f 0) (f 1) (f 2) (f 3) (by simpa only [← entries] using turns)
    refine ⟨f 0,fun a => (h a).trans ?_⟩
    simpa only [← entries,axisBit] using table (lamp a)
  · rintro ⟨pol,h⟩
    have base : OnDelivery axisBit ∧ ∀ (a : Setting) (i : Bool), axisBit (move i a) = !axisBit a := by
      unfold OnDelivery
      decide
    constructor
    · intro a b same
      rw [h a,h b,base.1 a b same]
    · intro a
      refine ⟨false,?_⟩
      rw [h,h,base.2]
      cases pol <;> cases axisBit a <;> rfl

end Astra.HeldCross316
