/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_an_eighth_turn_of_both_ways_is_first_order_on_the_joint
title: On the joint of two ways in the grid world an eighth turn of either way is an operation and a common multiple; an eighth turn of both, taken twice, is a plain multiple of the joint, so the first-order clause holds at every joint; and after both gain a side the pair of two numbers is their product as numbers of ways
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As listed in
 Thm_APFPaper5_K4_one_shared_quarter_turn_from_the_first_order_clause_at_one_joint_state.
 Def_APFPaper6_TurnRule (pass 60) for gmul, "The product of two numbers of ways", the multiplication
 the two-direction rule uses along a way.
status: PROVED of the joint of pass 87, in whole numbers. These do not derive the joint: they show the
 first-order condition of the general theorem is met by it. No declared input is consumed.
consumes_inputs: none.
statement:
 - (an_eighth_turn_of_either_way_is_an_operation_and_a_common_multiple) the eighth turn of a way, its
   number plus its quarter turn, as an operation on that way.
 - (an_eighth_turn_of_both_ways_taken_twice_is_a_plain_multiple) the first-order clause with the
   numbers minus four and nought.
 - (after_both_gain_a_side_the_pair_of_two_numbers_is_their_product) the pair of two numbers each
   wholly on the first side is the product gmul of the two.
not claimed: that two things at a place must hold this joint; that a pair of ways is a way with the
 product as its number (a lead); how often. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Theorems.Thm_APFPaper6_the_joint_of_two_ways_meets_what_the_shared_quarter_turn_follows_from
import Definitions.Def_APFPaper6_TurnRule
import Mathlib.Tactic.Ring

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TwoWays

/-- An eighth turn of either way is an operation on that way, and a common multiple of the joint. -/
theorem an_eighth_turn_of_either_way_is_an_operation_and_a_common_multiple (J : Joint2) :
    actFirst ⟨1, 1, 0, 0⟩ ⟨0, 0, 1, 1⟩ J = jcmul 1 1 J ∧
      actSecond ⟨1, 1, 0, 0⟩ ⟨0, 0, 1, 1⟩ J = jcmul 1 1 J := by
  constructor <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [actFirst, actSecond, opOn, cmul, nadd, jcmul] <;> ring

/-- An eighth turn of both ways, taken twice, is a plain multiple of the joint: the first-order clause
holds at every joint, with the numbers minus four and nought. -/
theorem an_eighth_turn_of_both_ways_taken_twice_is_a_plain_multiple (J : Joint2) :
    jcmul 1 1 (jcmul 1 1 (jcmul 1 1 (jcmul 1 1 J))) = jcmul (-4) 0 J := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [jcmul, cmul] <;> ring

/-- After both gain a side, the pair of two numbers is their product as numbers of ways. -/
theorem after_both_gain_a_side_the_pair_of_two_numbers_is_their_product (z w : ℤ × ℤ) :
    pairOf ⟨z.1, z.2, 0, 0⟩ ⟨w.1, w.2, 0, 0⟩ =
      (⟨(APFPaper6.TurnRule.gmul z w).1, (APFPaper6.TurnRule.gmul z w).2, 0, 0⟩, ⟨0, 0, 0, 0⟩) := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [pairOf, cmul, APFPaper6.TurnRule.gmul] <;> ring

end APFPaper6.TwoWays
