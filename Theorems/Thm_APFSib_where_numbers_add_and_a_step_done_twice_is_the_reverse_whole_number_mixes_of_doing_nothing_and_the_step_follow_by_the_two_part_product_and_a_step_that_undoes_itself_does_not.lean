/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_where_numbers_add_and_a_step_done_twice_is_the_reverse_whole_number_mixes_of_doing_nothing_and_the_step_follow_by_the_two_part_product_and_a_step_that_undoes_itself_does_not
title: Where numbers add and a step done twice is the reverse, whole-number mixes of doing nothing and the step
 follow one another by the builder's two-part product. A step that undoes itself gives another rule, under which
 two mixes that are not nought follow one another to nothing at all
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-03 17:34 Pacific: "i feel liek there is a simplication hanging in the
 air here..." and 17:43: "lets write the builder a note about this and get his thoughts". Directions, NOT
 rulings. The builder's Def_APFPaper6_TurnRule (gmul, standing SUPPLIED by its own header). This seat's file of
 17:36 (one ingredient). The builder's K1 file of 2026-11-25 on a two-sided defender, whose fork is a half turn
 or a quarter turn; read for this file in its header only.
status: PROVED, of any numbers that add. SUPPLIED and not derived: that numbers add (an additive group); that
 the step keeps sums; that the step done twice takes each number to the one that cancels it. No form of an
 input is typed or proposed. No file of the tree is changed.
statement: in words.
 1. (where_numbers_add_and_a_step_done_twice_is_the_reverse_one_mix_of_doing_nothing_and_the_step_after_another_is_the_mix_of_their_two_part_product)
    Take numbers that add, and a step that keeps sums and that done twice is the reverse. A mix is so many of
    doing nothing and so many of the step, both whole numbers. One mix done after another is the mix whose pair
    is the builder's two-part product of the two pairs.
 2. (where_numbers_add_and_a_step_done_twice_is_the_reverse_the_step_done_four_times_puts_every_number_back)
    The step done four times puts every number back.
 3. (the_step_alone_is_the_pair_nought_one_and_its_two_part_product_with_itself_is_the_reverse) The step alone
    is the pair (0, 1). Its two-part product with itself is (-1, 0), the reverse.
 4. (control_where_a_step_undoes_itself_one_mix_after_another_is_the_mix_with_the_second_parts_added_and_not_taken_away)
    Control. Where the step done twice is doing nothing, one mix after another is the mix with the product of
    the second parts added, where the two-part product takes it away.
 5. (control_where_a_step_undoes_itself_doing_nothing_and_the_step_after_doing_nothing_less_the_step_is_nothing_at_all)
    Control. Under such a step, the mix (1, 1) done after the mix (1, -1) takes every number to nought.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_TurnRule
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Module

set_option autoImplicit false

namespace APFSib.TwoPartFromTheReverse

open APFPaper6.TurnRule

/-- Statement 1. -/
theorem where_numbers_add_and_a_step_done_twice_is_the_reverse_one_mix_of_doing_nothing_and_the_step_after_another_is_the_mix_of_their_two_part_product
    {A : Type*} [AddCommGroup A] (J : A →+ A) (hJ : ∀ a, J (J a) = -a) (z w : ℤ × ℤ) (a : A) :
    z.1 • (w.1 • a + w.2 • J a) + z.2 • J (w.1 • a + w.2 • J a)
      = (gmul z w).1 • a + (gmul z w).2 • J a := by
  simp only [gmul, map_add, map_zsmul, hJ]
  module

/-- Statement 2. -/
theorem where_numbers_add_and_a_step_done_twice_is_the_reverse_the_step_done_four_times_puts_every_number_back
    {A : Type*} [AddCommGroup A] (J : A →+ A) (hJ : ∀ a, J (J a) = -a) (a : A) :
    J (J (J (J a))) = a := by
  rw [hJ, hJ, neg_neg]

/-- Statement 3. -/
theorem the_step_alone_is_the_pair_nought_one_and_its_two_part_product_with_itself_is_the_reverse :
    gmul (0, 1) (0, 1) = (-1, 0) := by
  decide

/-- Statement 4, a control. -/
theorem control_where_a_step_undoes_itself_one_mix_after_another_is_the_mix_with_the_second_parts_added_and_not_taken_away
    {A : Type*} [AddCommGroup A] (J : A →+ A) (hJ : ∀ a, J (J a) = a) (z w : ℤ × ℤ) (a : A) :
    z.1 • (w.1 • a + w.2 • J a) + z.2 • J (w.1 • a + w.2 • J a)
      = (z.1 * w.1 + z.2 * w.2) • a + (z.1 * w.2 + z.2 * w.1) • J a := by
  simp only [map_add, map_zsmul, hJ]
  module

/-- Statement 5, a control. -/
theorem control_where_a_step_undoes_itself_doing_nothing_and_the_step_after_doing_nothing_less_the_step_is_nothing_at_all
    {A : Type*} [AddCommGroup A] (J : A →+ A) (hJ : ∀ a, J (J a) = a) (a : A) :
    (1 : ℤ) • ((1 : ℤ) • a + (-1 : ℤ) • J a) + (1 : ℤ) • J ((1 : ℤ) • a + (-1 : ℤ) • J a) = 0 := by
  simp only [map_add, map_zsmul, hJ]
  module

end APFSib.TwoPartFromTheReverse
