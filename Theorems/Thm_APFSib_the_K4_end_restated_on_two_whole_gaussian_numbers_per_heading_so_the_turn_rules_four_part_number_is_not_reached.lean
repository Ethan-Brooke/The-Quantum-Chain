/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_the_K4_end_restated_on_two_whole_gaussian_numbers_per_heading_so_the_turn_rules_four_part_number_is_not_reached
title: The K4 end at a pair of places, restated on two whole Gaussian numbers per heading: the turn rule's four-part
 number is not reached
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 17:25 Pacific: "proceed", to Sib's question "Shall I restate the K4 and K5 ends
 on two Gaussian numbers per heading now, and answer Auditor 194A?" (the builder's tee-up of 17:17, advice (1)). FROM
 the K4 end, version 2 (row 2252, APFSib.TheK4EndV2), by the table, in APFSib.TheK4EndOnTwoGaussianNumbers. Beyond the
 table: statement 6's second part (a pairing that keeps the one rule in each way is the product), which does not touch
 the number, is the original Sib 541 theorem, named in full.
status: PROVED (standard axioms).
statement: the same eight parts as row 2252, word for word under the table.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFTwoG_the_k4_target_at_a_pair_of_places_the_models_two_ways_meet_it_on_the_two_gaussian_number
import Theorems.Thm_APFTwoG_a_words_move_is_its_effect_on_the_field_given_the_records_it_keeps_on_the_two_gaussian_number
import Theorems.Thm_APFTwoG_the_grid_of_two_ways_from_the_grid_of_one_way_on_the_two_gaussian_number
import Theorems.Thm_APFTwoG_the_one_rule_in_gaussian_numbers_on_the_two_gaussian_number
import Theorems.Thm_APFTwoG_two_ways_at_a_place_every_joint_a_sum_of_two_pairs_and_the_operations_commute_on_the_two_gaussian_number
import Theorems.Thm_APFSib_the_fold_from_the_one_rule_a_pairing_that_keeps_each_ways_tick_is_the_product_so_the_K4_end_takes_no_orientation_sentence

set_option autoImplicit false

namespace APFSib.TheK4EndOnTwoGaussianNumbers

open APFPaper1.Continuation APFTwoG APFPaper6.TurnRule3 APFTwoG.TwoWaysGrid APFTwoG.TheK4Target APFTwoG.GridK4
  APFTwoG.MoveGivenRecords APFTwoG.TheTwoWayGridFromOne APFOccupant.Crossings

/-- **The K4 end at a pair of places, restated on two whole Gaussian numbers per heading.** -/
theorem the_K4_end_at_a_pair_of_places (p0 q0 : V3) :
    K4Target TwoWays.actFirst TwoWays.actSecond ∧
    (∀ A B : NumG, GenF Words1 (at1 p0 (TwoWays.actFirst A B))) ∧
    (∀ C D : NumG, GenF Words2 (at2 q0 (TwoWays.actSecond C D))) ∧
    (∀ h : TwoWays.Joint2 → TwoWays.Joint2, GoesWith h →
      GenF (fun F => Words1 F ∨ Words2 F) (atPair p0 q0 h)) ∧
    (∀ F : JField → JField, Words1 F ∨ Words2 F →
      ∃ (c : TwoWaysGrid.Ctx) (W : WordFrom TwoWaysGrid.Fr c), F = wordField W.2 ∧
        ∀ x : TwoWaysGrid.St, Executes TwoWaysGrid.step W.2 x (wordRecs W.2 x.1, F x.2) ∨ F x.2 = noField) ∧
    (∀ a b : NumG, TwoWays.pairOf (TwoWays.quarter a) b = TwoWays.jquarter (TwoWays.pairOf a b) ∧
      TwoWays.pairOf a (TwoWays.quarter b) = TwoWays.jquarter (TwoWays.pairOf a b)) ∧
    -- 6. the fold, from the one rule
    (∀ q : NumG,
      (⟨(MarkWorld.relay q).r, (MarkWorld.relay q).x⟩ : GaussianInt) = ⟨q.r, q.x⟩ + iG * ⟨q.y, q.z⟩ ∧
      (⟨(MarkWorld.relay q).y, (MarkWorld.relay q).z⟩ : GaussianInt) = ⟨q.r, q.x⟩ - iG * ⟨q.y, q.z⟩) ∧
    (∀ β : GaussianInt → GaussianInt → GaussianInt,
      (∀ x y w, β (x + y) w = β x w + β y w) → (∀ z x y, β z (x + y) = β z x + β z y) →
      (∀ u v w, β (u + iG * v) w = β u w + iG * β v w) → (∀ z u v, β z (u + iG * v) = β z u + iG * β z v) →
      ∀ z w, β z w = β 1 1 * (z * w)) ∧
    -- 7. pairs and sums of pairs
    (∀ a b : NumG,
      ((⟨(TwoWays.pairOf a b).1.r, (TwoWays.pairOf a b).1.x⟩ : GaussianInt) = ⟨a.r, a.x⟩ * ⟨b.r, b.x⟩) ∧
      ((⟨(TwoWays.pairOf a b).1.y, (TwoWays.pairOf a b).1.z⟩ : GaussianInt) = ⟨a.r, a.x⟩ * ⟨b.y, b.z⟩) ∧
      ((⟨(TwoWays.pairOf a b).2.r, (TwoWays.pairOf a b).2.x⟩ : GaussianInt) = ⟨a.y, a.z⟩ * ⟨b.r, b.x⟩) ∧
      ((⟨(TwoWays.pairOf a b).2.y, (TwoWays.pairOf a b).2.z⟩ : GaussianInt) = ⟨a.y, a.z⟩ * ⟨b.y, b.z⟩)) ∧
    (∀ J : TwoWays.Joint2, J = TwoWays.jadd (TwoWays.pairOf ⟨1, 0, 0, 0⟩ J.1) (TwoWays.pairOf ⟨0, 0, 1, 0⟩ J.2)) ∧
    -- 8. the grid of two ways from the grid of one way
    (∀ (k : Fin 3) (ψ φ : V3 → NumG), tickFirst k (pairF ψ φ) = pairF (MarkGrid.tickField k ψ) φ) ∧
    (∀ (k : Fin 3) (ψ φ : V3 → NumG), tickSecond k (pairF ψ φ) = pairF ψ (MarkGrid.tickField k φ)) ∧
    (∀ (p : V3) (s : Bool) (ψ φ : V3 → NumG),
      madeFirstF p s (pairF ψ φ) = pairF (MarkGrid.onlyAt p (MarkWorld.partOn s (ψ p))) φ) ∧
    (∀ (q : V3) (t : Bool) (ψ φ : V3 → NumG),
      madeSecondF q t (pairF ψ φ) = pairF ψ (MarkGrid.onlyAt q (MarkWorld.partOn t (φ q)))) :=
  ⟨the_models_two_ways_meet_the_k4_target,
    fun A B => every_move_of_the_first_way_at_a_place_is_in_the_ring_of_its_words p0 A B,
    fun C D => every_move_of_the_second_way_at_a_place_is_in_the_ring_of_its_words q0 C D,
    fun h hh => the_grids_own_words_generate_every_move_at_a_pair_of_places p0 q0 h hh,
    fun F hF => every_word_of_row_1570_is_a_word_of_the_world_that_runs_or_whose_map_leaves_nought F hF,
    a_quarter_turn_of_either_way_is_the_joints_one_quarter_turn,
    APFTwoG.TheFoldFromTheRule.the_one_rule_in_gaussian_numbers,
    fun β hadd1 hadd2 hR1 hR2 => APFSib.TheFoldFromTheRule.a_pairing_that_keeps_the_one_rule_in_each_way_is_the_product β hadd1 hadd2 hR1 hR2,
    the_worlds_pair_is_the_gaussian_product,
    TwoWays.every_joint_is_a_sum_of_two_pairs,
    the_first_ways_tick_on_a_pair, the_second_ways_tick_on_a_pair,
    the_first_ways_making_on_a_pair, the_second_ways_making_on_a_pair⟩

end APFSib.TheK4EndOnTwoGaussianNumbers
