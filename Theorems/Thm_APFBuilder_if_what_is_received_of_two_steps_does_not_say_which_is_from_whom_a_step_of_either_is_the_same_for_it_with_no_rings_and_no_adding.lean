/-
name: APFBuilder_if_what_is_received_of_two_steps_does_not_say_which_is_from_whom_a_step_of_either_is_the_same_for_it_with_no_rings_and_no_adding
title: If what is received of two steps does not say which is from whom, a step of either is the same for it, with no rings and no adding
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on Sib's sentence of 22 December, 22:12, that what two hold does not say which of them took a step; research, under record 196.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. a_step_of_either_is_the_same: let the two steps be taken in either order, and either taken twice be one and the same change. If what is received of the two arrivals does not say which is from whom, a
    step of the one and a step of the other are the same for it.
 2. both_together: a step of both is then what either makes when taken twice.
 3. without_who: a control in which what is received says who.
note: That what two hold is received so is a premise. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_WhatIsReceivedOfTheStepsOfTwoOnAnythingAtAll

set_option autoImplicit false

namespace APFBuilder.EitherStep

variable {X Y : Type*} (a b : X → X) (F : X → X → Y)

/-- If the two steps can be taken in either order, if either step taken twice is one and the same change, and if what is
received does not say which arrival is from whom, then a step of the one and a step of the other are one and the same
for what is received. -/
theorem a_step_of_either_is_the_same (order : ∀ x, a (b x) = b (a x)) (twice : ∀ x, a (a x) = b (b x))
    (who : ∀ x y, F x y = F y x) (x : X) : received a b F (a x) = received a b F (b x) := by
  unfold received; rw [who, ← order, twice]

/-- And both steps together are the change that either makes when taken twice. -/
theorem both_together (order : ∀ x, a (b x) = b (a x)) (twice : ∀ x, a (a x) = b (b x))
    (who : ∀ x y, F x y = F y x) (x : X) : received a b F (a (b x)) = received a b F (a (a x)) :=
  (a_step_of_either_is_the_same a b F order twice who (b x)).trans (by rw [twice])

/-- The control: which arrival came first. The two steps are as before, and what is received says who. -/
theorem without_who : ∃ (a b : Bool × Bool → Bool × Bool) (F : Bool × Bool → Bool × Bool → Bool × Bool),
    (∀ x, a (b x) = b (a x)) ∧ (∀ x, a (a x) = b (b x)) ∧ ∃ x, received a b F (a x) ≠ received a b F (b x) :=
  ⟨fun x => (!x.1, x.2), fun x => (x.1, !x.2), fun x _ => x, by simp, by simp, (true, true), by simp [received]⟩

end APFBuilder.EitherStep
