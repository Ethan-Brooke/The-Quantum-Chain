/-
name: APFBuilder_if_what_two_hold_is_partly_the_ones_own_and_each_part_goes_on_being_what_it_is_the_part_that_stays_is_nought
title: If what two hold is partly the one's own, and each part goes on being what it is, the part that stays is nought
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/602, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Let what they hold be a part that takes the one's step and a part that stays, each going on so. If turning the one over turns
    over what they hold, the part that stays is nought, and the whole takes the step.
 2. So P10's second sentence holds of a joint that is partly each one's own in that sense.
 3. If the split may be made afresh at each step, the opposite rule passes too.
note: For MSG Sib 654, question 2. The one thing used of P10's first sentence is that the one turned over turns over what they hold. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_WhatTwoHoldAsAPartThatTakesTheStepAndAPartThatStays
import Theorems.Thm_APFSib_if_what_two_hold_takes_one_step_or_none_in_each_ones_own_step_and_adds_in_each_number_then_a_turn_of_either_is_a_turn_of_it_the_same_way_round
import Definitions.Def_APFSib_WhatTwoHoldTakesOneStepOrNoneInEachOnesOwnStep

set_option autoImplicit false

namespace Builder.PartlyOwn602

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing APFSib.OwnStep

open APFSib.OneStepOrNone

/-- **1. The part that stays is nought,** and what they hold takes the step whole. The one premise of P10's first sentence that is
used: turn the one over, and what they hold is turned over. -/
theorem the_part_that_stays_is_nought (f : G → G) (s : Split f) (hr : ∀ x, f (-x) = -f x) (x : G) :
    s.rest x = 0 ∧ f (quarter * x) = quarter * f x := by
  have z : ∀ x, s.rest x = 0 := by
    intro x
    have t : f (quarter * (quarter * x)) = quarter * (quarter * s.own x) + s.rest x := by
      rw [s.sum, s.steps, s.steps, s.stays, s.stays]
    rw [twice, twice, hr, s.sum] at t
    have d : s.rest x = -s.rest x := by linear_combination -t
    exact only_nought _ (Or.inl d)
  exact ⟨z x, by rw [s.sum, s.sum x, s.steps, s.stays, z x]; ring⟩

/-- **So P10's second sentence holds of a joint that is partly each one's own,** if each part goes on being what it is. -/
theorem a_turn_of_either_when_partly_own (B : G →+ G →+ G) (h1 : ∀ y, Nonempty (Split fun x => B x y))
    (h2 : ∀ x, Nonempty (Split fun y => B x y)) (x y : G) :
    B (quarter * x) y = quarter * B x y ∧ B x (quarter * y) = quarter * B x y :=
  ⟨(the_part_that_stays_is_nought _ (h1 y).some (fun x => by simp) x).2,
    (the_part_that_stays_is_nought _ (h2 x).some (fun y => by simp) y).2⟩

/-- The product meets it, with nothing that stays. -/
theorem the_product_is_wholly_own (y : G) : Nonempty (Split fun x => product x y) :=
  ⟨⟨fun x => x * y, fun _ => 0, fun x => by simp [product], fun x => mul_assoc _ _ _, fun _ => rfl⟩⟩

/-- **2. If the split may be made afresh at each step, the opposite rule passes too.** Its value is a part and a rest, and one step on
it is that part a quarter turn on, and that rest. -/
theorem split_afresh_the_opposite_rule_passes (x y : G) :
    ∃ own rest : G, star x * y = own + rest ∧ star (quarter * x) * y = quarter * own + rest := by
  have sk : star quarter = -quarter := by decide
  refine ⟨quarter * (star x * y), star x * y - quarter * (star x * y), by ring, ?_⟩
  rw [star_mul, sk]
  linear_combination -(star x * y) * q2

end Builder.PartlyOwn602
