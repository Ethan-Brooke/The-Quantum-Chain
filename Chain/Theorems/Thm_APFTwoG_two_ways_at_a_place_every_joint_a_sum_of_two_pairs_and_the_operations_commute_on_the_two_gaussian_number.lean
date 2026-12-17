/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFTwoG_two_ways_at_a_place_every_joint_a_sum_of_two_pairs_and_the_operations_commute_on_the_two_gaussian_number
title: Two ways at a place with marks, on a supplied joint: operations on one way act on the joint, commute with
 operations on the other, leave it as it was when they do nothing, share the common quarter turn, and every joint is a
 sum of pairs (the clauses K4 lists); an operation is fixed by what it does to the joint with a reference of the same
 type, and the makings share out the weight (clauses K5 lists); the mirror image is no such operation; and on the
 antisymmetric joint the two ways are on opposite sides of every mark, restated on two whole Gaussian numbers per
 heading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 17:25 Pacific: "proceed", to Sib's question "Shall I restate the K4 and K5 ends
 on two Gaussian numbers per heading now, and answer Auditor 194A?" (the builder's tee-up of 17:17, advice (1)).
 RESTATED from Thm_APFPaper6_two_ways_at_a_place_the_forms_of_K4_and_K5 by the table of
 Def_APFTwoG_AWaysNumberAsTwoWholeGaussianNumbersOneForEachHeadingTheirSumAndWholeMultiples: Num4 -> NumG, nadd ->
 gadd, nscale -> gscale, and the namespaces that touch the number moved under APFTwoG. Changed beyond the table: only
 the three theorems the ends reach are kept (operations_on_the_two_ways_commute,
 doing_nothing_to_a_way_leaves_the_joint, every_joint_is_a_sum_of_two_pairs), with the imports they need.
 checks/RESTATEMENT_DIFF.txt shows every line.
status: PROVED of a SUPPLIED joint. NOT RULED: nothing on file says what two things at a place hold. No declared input
 is consumed. The clauses of K4 and K5 are met as FORMS on this joint. K4 asks that the balanced product be derived
 from orientation preservation; here it is supplied. K5's positivity clause holds here for a plain reason: the
 operations act on the numbers themselves, and a weight is a sum of squares. No words, records or bills are built for
 two ways; the eight declared forms are not checked of two ways.
statement: - (the_joint_of_two_numbers_is_the_K_layers_pair, the_common_quarter_turn_is_the_K_layers) the joint here
 is the K layer's joint of 2026-11-13, on whole coordinates. -
 (the_common_quarter_turn_of_either_way_is_that_of_the_joint) orientation-synchronized. -
 (an_operation_on_the_first_way_acts_on_a_pair, an_operation_on_the_second_way_acts_on_a_pair,
 operations_on_the_two_ways_commute, doing_nothing_to_a_way_leaves_the_joint, every_joint_is_a_sum_of_two_pairs)
 commuting, unital, generating. - (the_turn_is_an_operation_on_a_way, a_making_is_an_operation_on_a_way,
 the_turn_on_real_coordinates_is_the_turn, the_turn_extends_to_joints_by_the_K_layers_theorem,
 a_making_extends_to_joints_by_the_K_layers_theorem) the world's turn and makings are such operations, and extend to
 joints by the K layer's own theorem. - (an_operation_on_a_way_goes_with_the_common_quarter_turn,
 the_mirror_image_sees_the_common_turn_the_other_way_round, the_mirror_image_is_no_operation_on_one_way) the mirror
 image of pass 87 turns the common quarter turn the other way round, so it is not an operation on one way of a joint.
 - (an_operation_is_fixed_by_what_it_does_to_the_joint_with_a_reference,
 the_two_makings_share_out_the_weight_of_a_joint, the_turn_of_one_way_doubles_the_weight_of_a_joint,
 the_weight_of_a_joint_is_never_below_nought) the clauses K5 lists. - (the_antisymmetric_joint_is_antisymmetric,
 turning_both_ways_keeps_a_joint_antisymmetric, on_an_antisymmetric_joint_the_two_ways_are_on_opposite_sides,
 after_any_number_of_turns_of_both_the_two_ways_are_on_opposite_sides) on the antisymmetric joint, at every mark,
 after the first way gains a side the second can gain only the other side.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFTwoG_TwoWaysAtAPlaceOnTheTwoGaussianNumber
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFTwoG.TwoWays


/-- Commuting: an operation on the first way and an operation on the second can be done in either
order. -/
theorem operations_on_the_two_ways_commute (A B A' B' : NumG) (J : Joint2) :
    actFirst A B (actSecond A' B' J) = actSecond A' B' (actFirst A B J) := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [actFirst, actSecond, opOn, cmul, gadd] <;> ring

/-- Unital: doing nothing to a way leaves the joint as it was. -/
theorem doing_nothing_to_a_way_leaves_the_joint (J : Joint2) :
    actFirst ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ J = J ∧ actSecond ⟨1, 0, 0, 0⟩ ⟨0, 0, 1, 0⟩ J = J := by
  constructor <;> refine Prod.ext ?_ ?_ <;> ext <;>
    simp only [actFirst, actSecond, opOn, cmul, gadd] <;> ring

/-- Generating: every joint is a sum of two pairs. -/
theorem every_joint_is_a_sum_of_two_pairs (J : Joint2) :
    J = jadd (pairOf ⟨1, 0, 0, 0⟩ J.1) (pairOf ⟨0, 0, 1, 0⟩ J.2) := by
  refine Prod.ext ?_ ?_ <;> ext <;> simp only [jadd, pairOf, cmul, gadd] <;> ring


