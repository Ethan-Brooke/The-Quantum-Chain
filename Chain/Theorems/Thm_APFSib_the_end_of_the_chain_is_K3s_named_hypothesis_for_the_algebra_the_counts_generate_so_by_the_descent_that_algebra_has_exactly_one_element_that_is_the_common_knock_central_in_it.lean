/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_end_of_the_chain_is_K3s_named_hypothesis_for_the_algebra_the_counts_generate_so_by_the_descent_that_algebra_has_exactly_one_element_that_is_the_common_knock_central_in_it
title: The join between the chain of today and the quantum chain of Paper 5
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Record 98 of this morning cut the general theorem at K3 and took K3 as one named hypothesis: a quarter
 turn on a faithful image. That is, the map is faithful, and some element squares to minus one, commutes with
 the image, and keeps it (this seat's definition of this morning, QuarterTurnOnAFaithfulImage).
status: PROVED as stated, each theorem on the hypotheses it names. Built at this seat with no message. Nothing
 is derived from the inputs.
statement: in words. the end of today's chain is that hypothesis, for the algebra that the counts generate, with
 the map the inclusion of that algebra among the tables and the element the common knock. 1. For any set of
 tables: a square root of minus one that lies in what they generate and commutes with all of it is K3's named
 hypothesis for what they generate. 2. So under the seven hypotheses on a count, the common knock is K3's named
 hypothesis for the algebra the counts generate. 3. In the library's own world of a number at a place it is so
 with no hypothesis. 4. So by the descent of this morning, that algebra has exactly one element that is the
 common knock, it commutes with all of the algebra, and it squares to minus one. 5. So that algebra has a
 central square root of minus one.
note: What this is not. K3 for any fragment: the algebra here is the counts' at one place, in a supplied world.
 The join of that algebra to the readout quotient of K2 for any fragment is not typed. Nothing of K4, K5 or the
 far end is touched. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed,
 or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_K3s_named_hypothesis_gives_one_central_element_squaring_to_minus_one_and_holds_for_some_quarter_turn_just_when_the_map_is_faithful_and_the_algebra_has_one
import Theorems.Thm_APFSib_the_librarys_number_at_a_place_is_an_instance_of_the_chain_joined_and_where_the_knock_of_one_arm_is_a_process_the_counts_alone_generate_the_central_square_root_of_minus_one

set_option autoImplicit false

namespace APFSib.ChainToK3

open Matrix APFSib.ChainJoined APFSib.NumberAsArms APFSib.K3Cut APFSib.K3CutThm

/-- 1. A square root of minus one that lies in what a set of tables generates and commutes with all of it
is K3's named hypothesis for what they generate. -/
theorem a_square_root_of_minus_one_that_lies_in_what_tables_generate_and_commutes_with_all_of_it_is_K3s_named_hypothesis_for_it
    (G : Set Proc) (J : Proc) (hJ : J ∈ StarAlgebra.adjoin ℝ G) (hsq : J * J = -1)
    (hC : ∀ b ∈ StarAlgebra.adjoin ℝ G, J * b = b * J) :
    QuarterTurnOnAFaithfulImage (StarAlgebra.adjoin ℝ G).toSubalgebra.val.toRingHom J := by
  refine ⟨?_, hsq, ?_, ?_⟩
  · intro a b h
    exact Subtype.ext h
  · intro a
    exact hC a.1 a.2
  · intro a
    exact ⟨⟨J * a.1, mul_mem (show J ∈ (StarAlgebra.adjoin ℝ G).toSubalgebra from hJ) a.2⟩, rfl⟩

/-- 2. Under the seven hypotheses on a count, the common knock is K3's named hypothesis for the algebra
the counts generate. -/
theorem under_the_seven_hypotheses_the_common_knock_is_K3s_named_hypothesis_for_the_algebra_the_counts_generate
    (S : ℝ × ℝ → ℝ) (P : Set Proc)
    (pairs_only : ∀ a b c : ℝ × ℝ,
      S (a + b + c) + S a + S b + S c = S (a + b) + S (a + c) + S (b + c))
    (not_below_nought : ∀ w, 0 ≤ S w)
    (scaling_down_scores_no_more : ∀ (t : ℝ) (w : ℝ × ℝ), 0 ≤ t → t ≤ 1 → S (t • w) ≤ S w)
    (the_unit_scores_something : S (1, 0) ≠ 0)
    (doing_nothing_is_a_process : (1 : Proc) ∈ P)
    (no_count_after_a_process_sees_the_common_knock : NoCountSeesTheCommonKnock S P)
    (the_knock_of_the_second_arm_is_a_process : onArm₁ + knockBoth * onArm₂ ∈ P) :
    QuarterTurnOnAFaithfulImage (StarAlgebra.adjoin ℝ (effects P)).toSubalgebra.val.toRingHom
      knockBoth := by
  obtain ⟨-, hk, hC, hsq⟩ :=
    the_chain_joined_where_the_knock_of_the_second_arm_is_a_process_the_counts_alone_generate_a_central_square_root_of_minus_one
      S P pairs_only not_below_nought scaling_down_scores_no_more the_unit_scores_something
      doing_nothing_is_a_process no_count_after_a_process_sees_the_common_knock
      the_knock_of_the_second_arm_is_a_process
  exact
    a_square_root_of_minus_one_that_lies_in_what_tables_generate_and_commutes_with_all_of_it_is_K3s_named_hypothesis_for_it
      (effects P) knockBoth hk hsq hC

/-- 3. In the library's own world of a number at a place, with no hypothesis. -/
theorem in_the_librarys_world_the_common_knock_is_K3s_named_hypothesis_for_the_algebra_the_counts_generate :
    QuarterTurnOnAFaithfulImage
      (StarAlgebra.adjoin ℝ (effects operationsOnAWay)).toSubalgebra.val.toRingHom knockBoth := by
  obtain ⟨-, hk, hC, hsq⟩ :=
    the_librarys_number_at_a_place_is_an_instance_the_turn_in_place_by_the_grids_unit_is_a_central_square_root_of_minus_one_of_what_the_counts_generate
  exact
    a_square_root_of_minus_one_that_lies_in_what_tables_generate_and_commutes_with_all_of_it_is_K3s_named_hypothesis_for_it
      (effects operationsOnAWay) knockBoth hk hsq hC

/-- 4. By the descent: the algebra the counts generate has exactly one element that is the common knock,
it commutes with all of the algebra, and it squares to minus one. -/
theorem by_the_descent_the_algebra_the_counts_generate_has_exactly_one_element_that_is_the_common_knock_and_it_is_central_and_squares_to_minus_one :
    ∃ j : (StarAlgebra.adjoin ℝ (effects operationsOnAWay)).toSubalgebra,
      (StarAlgebra.adjoin ℝ (effects operationsOnAWay)).toSubalgebra.val.toRingHom j = knockBoth ∧
      (∀ a, j * a = a * j) ∧ j * j = -1 ∧
      ∀ j', (StarAlgebra.adjoin ℝ (effects operationsOnAWay)).toSubalgebra.val.toRingHom j' =
        knockBoth → j' = j :=
  the_named_hypothesis_gives_exactly_one_central_element_squaring_to_minus_one _ _
    in_the_librarys_world_the_common_knock_is_K3s_named_hypothesis_for_the_algebra_the_counts_generate

/-- 5. So the algebra the counts generate has a central square root of minus one. -/
theorem the_algebra_the_counts_generate_has_a_central_square_root_of_minus_one :
    HasCentralSquareRootOfMinusOne (StarAlgebra.adjoin ℝ (effects operationsOnAWay)).toSubalgebra := by
  obtain ⟨j, -, hc, hsq, -⟩ :=
    by_the_descent_the_algebra_the_counts_generate_has_exactly_one_element_that_is_the_common_knock_and_it_is_central_and_squares_to_minus_one
  exact ⟨j, hsq, hc⟩

end APFSib.ChainToK3
