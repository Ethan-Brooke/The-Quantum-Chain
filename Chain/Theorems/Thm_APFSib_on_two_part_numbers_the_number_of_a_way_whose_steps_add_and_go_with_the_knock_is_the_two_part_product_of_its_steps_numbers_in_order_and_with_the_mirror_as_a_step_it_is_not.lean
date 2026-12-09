/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_on_two_part_numbers_the_number_of_a_way_whose_steps_add_and_go_with_the_knock_is_the_two_part_product_of_its_steps_numbers_in_order_and_with_the_mirror_as_a_step_it_is_not
title: On two-part numbers, the number of a way whose steps add and go with the knock is the two-part product of
 its steps' numbers taken in order. With the mirror as a step it is not
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-03 18:15 Pacific: "Builder replied, see their work and progress". A
 direction, NOT a ruling. The builder's file of pass 349 (row 327), statement 1, which this file imports and
 uses: a step that adds and goes with the knock is gmul by its value at one. The builder's reply of 18:10,
 question 1. This seat's note of 17:51, section 4: "A way as a mix is assumed".
status: PROVED, on the builder's statement 1. SUPPLIED and not derived: that a way's number is one two-part
 number of whole parts; that each step adds; that each step goes with the knock. No form of an input is typed
 or proposed. No file of the tree is changed.
statement: in words. A step's number is what the step makes of the number one. A way's number is what its steps,
 taken in order, make of the number one.
 1. (one_step_after_another_has_for_its_number_the_two_part_product_of_their_numbers) Where the later step adds
    and goes with the knock, the number of one step after another is the two-part product of their numbers.
 2. (one_step_after_another_goes_with_the_knock_where_each_does) Where each of two steps goes with the knock, so
    does one after the other.
 3. (the_number_of_a_way_is_the_two_part_product_of_the_numbers_of_its_steps_taken_in_order) For a way of any
    length whose steps each add and go with the knock, the way's number is the two-part product of its steps'
    numbers taken in order.
 4. (control_with_the_mirror_as_a_step_the_number_of_a_way_is_not_the_two_part_product_of_its_steps_numbers)
    Control. The mirror adds and does not go with the knock. Its number is that of doing nothing. The way
    "a knock, then the mirror" has the number (0, -1); the product of its steps' numbers is (0, 1).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFPaper6_a_step_on_two_part_numbers_that_adds_and_goes_with_the_knock_is_a_product_the_mirror_turns_the_knock_round_and_in_numbers_mod_two_doing_nothing_is_a_quarter_turn
import Mathlib.Algebra.Group.Prod

set_option autoImplicit false

namespace APFSib.AlongTheWay

open APFPaper6.TurnRule APFPaper6.MixesGoWithTheKnock

/-- Statement 1. -/
theorem one_step_after_another_has_for_its_number_the_two_part_product_of_their_numbers
    (f g : ℤ × ℤ →+ ℤ × ℤ) (hf : ∀ z, f (gmul (0, 1) z) = gmul (0, 1) (f z)) :
    f (g (1, 0)) = gmul (f (1, 0)) (g (1, 0)) :=
  a_map_of_two_part_numbers_that_adds_and_goes_with_the_knock_is_gmul_by_its_value_at_one f hf (g (1, 0))

/-- Statement 2. -/
theorem one_step_after_another_goes_with_the_knock_where_each_does
    (f g : ℤ × ℤ →+ ℤ × ℤ) (hf : ∀ z, f (gmul (0, 1) z) = gmul (0, 1) (f z))
    (hg : ∀ z, g (gmul (0, 1) z) = gmul (0, 1) (g z)) (z : ℤ × ℤ) :
    f (g (gmul (0, 1) z)) = gmul (0, 1) (f (g z)) := by
  rw [hg, hf]

/-- Statement 3. -/
theorem the_number_of_a_way_is_the_two_part_product_of_the_numbers_of_its_steps_taken_in_order
    (steps : List (ℤ × ℤ →+ ℤ × ℤ))
    (h : ∀ f ∈ steps, ∀ z, f (gmul (0, 1) z) = gmul (0, 1) (f z)) :
    steps.foldr (fun f acc => f acc) (1, 0)
      = steps.foldr (fun f acc => gmul (f (1, 0)) acc) (1, 0) := by
  induction steps with
  | nil => rfl
  | cons f t ih =>
    have ht : ∀ g ∈ t, ∀ z, g (gmul (0, 1) z) = gmul (0, 1) (g z) :=
      fun g hg => h g (List.mem_cons.mpr (Or.inr hg))
    simp only [List.foldr_cons]
    rw [ih ht]
    exact a_map_of_two_part_numbers_that_adds_and_goes_with_the_knock_is_gmul_by_its_value_at_one f
      (h f (List.mem_cons.mpr (Or.inl rfl))) _

/-- Statement 4, a control. The mirror keeps the first part and turns the second over. -/
theorem control_with_the_mirror_as_a_step_the_number_of_a_way_is_not_the_two_part_product_of_its_steps_numbers :
    (AddMonoidHom.prodMap (AddMonoidHom.id ℤ) (-AddMonoidHom.id ℤ)) (1, 0) = ((1 : ℤ), (0 : ℤ)) ∧
      (AddMonoidHom.prodMap (AddMonoidHom.id ℤ) (-AddMonoidHom.id ℤ)) (gmul (0, 1) (1, 0)) = ((0 : ℤ), (-1 : ℤ)) ∧
      gmul ((AddMonoidHom.prodMap (AddMonoidHom.id ℤ) (-AddMonoidHom.id ℤ)) (1, 0)) (gmul (0, 1) (1, 0))
        = ((0 : ℤ), (1 : ℤ)) := by
  refine ⟨by simp, by simp [gmul], by simp [gmul]⟩

end APFSib.AlongTheWay
