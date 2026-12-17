/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196; offered as the K4 end of record in place
 of Sib 540's)
name: APFSib_the_K4_end_version_2_clauses_25_to_28_on_the_grids_own_words_with_their_records_the_fold_from_the_one_rule_and_the_grid_of_two_ways_from_one
title: The K4 end, version 2: clauses 25 to 28 on the grid's own words with their records, the fold from the one rule,
 and the grid of two ways from the grid of one way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 16:37 Pacific: "lets derive its calls", of the K4 end (Sib 540). Version 2
 differs from Sib 540's end in statement 6 only: the fold is had from the one rule, not from record 200's sentence,
 and statement 7 adds that every joint is a sum of two pairs (APFPaper6.TwoWays.every_joint_is_a_sum_of_two_pairs).
status: PROVED (standard axioms).
statement: in words. At any pair of places p0 and q0 of the grid of two ways:
 1. (Clauses 25 to 28.) The two ways' moves meet the K4 target (row 1568).
 2. Each way's moves, done at its place, are in the ring of its own words (row 1570, 8 and 9).
 3. (Clause 28 on the grid's own words.) Every move of the joint that goes with sums and with the common quarter turn,
    done at the pair alone, is in the ring the two ways' own words generate (row 1570, 11).
 4. (With the records read.) Every such word is a word of the world: run from any state, it runs, keeping its records
    and leaving its map of the field, or its map leaves nought there (row 2228).
 5. (Clause 27 on the world's pair.) A quarter turn of either way's number turns the pair by the joint's one quarter
    turn (row 2232).
 6. (The fold, from the one rule.) The one rule turns a way's parts u, v to u + i v and u - i v; every pairing of two
    Gaussian numbers that adds in each way and keeps the one rule in each way's index is the product, times its value
    at one and one.
 7. (Pairs and sums of pairs.) The world's pair is the Gaussian product on each pair of headings, and every joint is
    a sum of two pairs.
 8. (The grid of two ways from the grid of one way.) On every pair, each way's tick and making is the one-way tick or
    making of that way's field (row 2232).
note: What it takes, beyond the calculus: the grid of one way (record 107 and the relay), whose rule 6 uses and on
 which 8 builds; call 8 as record 141 says it ("whatever holds or carries held ways"), which a joint of two ways is,
 for its numbers being Gaussian numbers; record 207, a reading of Paper 5's word "generate" in clause 28 (2 and 3);
 the scope of one pair of places. No orientation sentence: record 200 is not taken. No 00:55 ruling as such: its
 "sums of pairs" is a theorem of the world's joint (7), and its "one quarter turn shared" follows from the rule (6).
 Offered as the K4 end of record in place of Sib 540's: the count is the builder's, the check the Auditor's, the
 landing the author's word. Research row until then: not an installed count change (record 196). No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_k4_target_at_a_pair_of_places_the_models_two_ways_meet_it_each_ways_turn_and_makings_generate_every_move_turns_alone_or_makings_alone_do_not
import Theorems.Thm_APFSib_a_words_move_is_its_effect_on_the_field_given_the_records_it_keeps_it_runs_or_its_map_leaves_nought_and_every_word_of_row_1570_is_such_a_word_of_the_world
import Theorems.Thm_APFSib_the_grid_of_two_ways_derived_from_the_grid_of_one_way_and_the_fold_on_every_pair_each_ways_tick_and_making_is_the_one_way_ones_on_its_own_field
import Theorems.Thm_APFSib_the_fold_from_the_one_rule_a_pairing_that_keeps_each_ways_tick_is_the_product_so_the_K4_end_takes_no_orientation_sentence

set_option autoImplicit false

namespace APFSib.TheK4EndV2

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFOne.TheK4Target APFOne.GridK4
  APFSib.MoveGivenRecords APFSib.TheTwoWayGridFromOne APFSib.TheFoldFromTheRule APFOccupant.Crossings

/-- **The K4 end at a pair of places, version 2.** -/
theorem the_K4_end_at_a_pair_of_places (p0 q0 : V3) :
    K4Target TwoWays.actFirst TwoWays.actSecond ∧
    (∀ A B : Num4, GenF Words1 (at1 p0 (TwoWays.actFirst A B))) ∧
    (∀ C D : Num4, GenF Words2 (at2 q0 (TwoWays.actSecond C D))) ∧
    (∀ h : TwoWays.Joint2 → TwoWays.Joint2, GoesWith h →
      GenF (fun F => Words1 F ∨ Words2 F) (atPair p0 q0 h)) ∧
    (∀ F : JField → JField, Words1 F ∨ Words2 F →
      ∃ (c : TwoWaysGrid.Ctx) (W : WordFrom TwoWaysGrid.Fr c), F = wordField W.2 ∧
        ∀ x : TwoWaysGrid.St, Executes TwoWaysGrid.step W.2 x (wordRecs W.2 x.1, F x.2) ∨ F x.2 = noField) ∧
    (∀ a b : Num4, TwoWays.pairOf (TwoWays.quarter a) b = TwoWays.jquarter (TwoWays.pairOf a b) ∧
      TwoWays.pairOf a (TwoWays.quarter b) = TwoWays.jquarter (TwoWays.pairOf a b)) ∧
    -- 6. the fold, from the one rule
    (∀ q : Num4,
      (⟨(MarkWorld.relay q).r, (MarkWorld.relay q).x⟩ : GaussianInt) = ⟨q.r, q.x⟩ + iG * ⟨q.y, q.z⟩ ∧
      (⟨(MarkWorld.relay q).y, (MarkWorld.relay q).z⟩ : GaussianInt) = ⟨q.r, q.x⟩ - iG * ⟨q.y, q.z⟩) ∧
    (∀ β : GaussianInt → GaussianInt → GaussianInt,
      (∀ x y w, β (x + y) w = β x w + β y w) → (∀ z x y, β z (x + y) = β z x + β z y) →
      (∀ u v w, β (u + iG * v) w = β u w + iG * β v w) → (∀ z u v, β z (u + iG * v) = β z u + iG * β z v) →
      ∀ z w, β z w = β 1 1 * (z * w)) ∧
    -- 7. pairs and sums of pairs
    (∀ a b : Num4,
      ((⟨(TwoWays.pairOf a b).1.r, (TwoWays.pairOf a b).1.x⟩ : GaussianInt) = ⟨a.r, a.x⟩ * ⟨b.r, b.x⟩) ∧
      ((⟨(TwoWays.pairOf a b).1.y, (TwoWays.pairOf a b).1.z⟩ : GaussianInt) = ⟨a.r, a.x⟩ * ⟨b.y, b.z⟩) ∧
      ((⟨(TwoWays.pairOf a b).2.r, (TwoWays.pairOf a b).2.x⟩ : GaussianInt) = ⟨a.y, a.z⟩ * ⟨b.r, b.x⟩) ∧
      ((⟨(TwoWays.pairOf a b).2.y, (TwoWays.pairOf a b).2.z⟩ : GaussianInt) = ⟨a.y, a.z⟩ * ⟨b.y, b.z⟩)) ∧
    (∀ J : TwoWays.Joint2, J = TwoWays.jadd (TwoWays.pairOf ⟨1, 0, 0, 0⟩ J.1) (TwoWays.pairOf ⟨0, 0, 1, 0⟩ J.2)) ∧
    -- 8. the grid of two ways from the grid of one way
    (∀ (k : Fin 3) (ψ φ : V3 → Num4), tickFirst k (pairF ψ φ) = pairF (MarkGrid.tickField k ψ) φ) ∧
    (∀ (k : Fin 3) (ψ φ : V3 → Num4), tickSecond k (pairF ψ φ) = pairF ψ (MarkGrid.tickField k φ)) ∧
    (∀ (p : V3) (s : Bool) (ψ φ : V3 → Num4),
      madeFirstF p s (pairF ψ φ) = pairF (MarkGrid.onlyAt p (MarkWorld.partOn s (ψ p))) φ) ∧
    (∀ (q : V3) (t : Bool) (ψ φ : V3 → Num4),
      madeSecondF q t (pairF ψ φ) = pairF ψ (MarkGrid.onlyAt q (MarkWorld.partOn t (φ q)))) :=
  ⟨the_models_two_ways_meet_the_k4_target,
    fun A B => every_move_of_the_first_way_at_a_place_is_in_the_ring_of_its_words p0 A B,
    fun C D => every_move_of_the_second_way_at_a_place_is_in_the_ring_of_its_words q0 C D,
    fun h hh => the_grids_own_words_generate_every_move_at_a_pair_of_places p0 q0 h hh,
    fun F hF => every_word_of_row_1570_is_a_word_of_the_world_that_runs_or_whose_map_leaves_nought F hF,
    a_quarter_turn_of_either_way_is_the_joints_one_quarter_turn,
    the_one_rule_in_gaussian_numbers,
    fun β hadd1 hadd2 hR1 hR2 => a_pairing_that_keeps_the_one_rule_in_each_way_is_the_product β hadd1 hadd2 hR1 hR2,
    the_worlds_pair_is_the_gaussian_product,
    TwoWays.every_joint_is_a_sum_of_two_pairs,
    the_first_ways_tick_on_a_pair, the_second_ways_tick_on_a_pair,
    the_first_ways_making_on_a_pair, the_second_ways_making_on_a_pair⟩

end APFSib.TheK4EndV2
