/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196; offered as the K4 end of record)
name: APFSib_the_K4_end_at_a_pair_of_places_clauses_25_to_28_on_the_grids_own_words_run_with_their_records_the_fold_derived_and_the_grid_of_two_ways_from_one
title: The K4 end at a pair of places: clauses 25 to 28 on the grid's own words, run with their records, the fold
 derived, and the grid of two ways from the grid of one way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 16:30 Pacific: "we have all of those items - lets get after it", of the list in
 Sib 539 section 4. Built on row 1568 (the K4 target met by the two ways' moves), row 1570 (the grid's own words
 generate every move at a pair of places), Sib 538 (rows 2227, 2228: a word's move is its effect on the field given
 the records it keeps) and Sib 539 (the fold derived; the grid of two ways from the grid of one way).
status: PROVED (standard axioms).
statement: in words. At any pair of places p0 and q0 of the grid of two ways:
 1. (Clauses 25 to 28.) The two ways' moves meet the K4 target: each embedding keeps composites and sums and tells
    operations apart; a move of one way and a move of the other commute (25); doing nothing on a way is doing
    nothing on the joint (26); each way's quarter turn is the joint's common quarter turn (27); every move of the
    joint that goes with sums and with the common quarter turn is in the ring the two ways' moves generate (28).
 2. (Each way's moves are its own words.) Every move of the first way, done at p0, is in the ring of the first way's
    own words; every move of the second way, done at q0, in the ring of the second's.
 3. (Clause 28 on the grid's own words.) Every move of the joint that goes with sums and with the common quarter
    turn, done at the pair alone, is in the ring the two ways' own words generate.
 4. (With the records read.) Every such word is a word of the world; run from any state, it runs, keeping its
    records and leaving its map of the field, or its map leaves nought there.
 5. (Clause 27 on the world's pair.) A quarter turn of either way's number turns the pair by the joint's one quarter
    turn.
 6. (The fold, derived.) Every pairing of two Gaussian numbers on two outputs that adds in each way, the first way's
    turn acting as the carrier's own and the second way's read the same way round, is the product, times its value
    at one and one.
 7. (The world's pair is that product.) On each pair of headings the world's pair is the Gaussian product of the two
    ways' numbers.
 8. (The grid of two ways from the grid of one way.) On every pair, each way's tick and making is the one-way tick
    or making of that way's field.
note: What it takes, beyond the calculus. The grid of one way (record 107 and the relay; its tick and making are the
 master's MarkGrid ones); pairs and sums of pairs (the 20 November 00:55 ruling's first half: 6's additivity in each
 way); call 8 as record 141 restates it, read of the joint (6's carrier of two outputs, the Gaussian numbers); record
 200 (6's "read the same way round", a positive cross term; it counts in place of record 180, as record 200 says);
 record 207 (the ring of words, sums included, in 2 and 3); the scope of one pair of places. Not in it: moves across
 the grid; a joint of more than two ways; anything of K5 or the far end. Offered as the K4 end of record: the count
 of what it reaches is the builder's, the check the Auditor's, the landing the author's word. Research row until then:
 not an installed count change (record 196). No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_k4_target_at_a_pair_of_places_the_models_two_ways_meet_it_each_ways_turn_and_makings_generate_every_move_turns_alone_or_makings_alone_do_not
import Theorems.Thm_APFSib_a_words_move_is_its_effect_on_the_field_given_the_records_it_keeps_it_runs_or_its_map_leaves_nought_and_every_word_of_row_1570_is_such_a_word_of_the_world
import Theorems.Thm_APFSib_the_grid_of_two_ways_derived_from_the_grid_of_one_way_and_the_fold_on_every_pair_each_ways_tick_and_making_is_the_one_way_ones_on_its_own_field

set_option autoImplicit false

namespace APFSib.TheK4End

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFOne.TheK4Target APFOne.GridK4
  APFSib.MoveGivenRecords APFSib.TheFold APFSib.TheTwoWayGridFromOne APFOccupant.Crossings

/-- **The K4 end at a pair of places.** -/
theorem the_K4_end_at_a_pair_of_places (p0 q0 : V3) :
    -- 1. clauses 25 to 28, by the two ways' moves
    K4Target TwoWays.actFirst TwoWays.actSecond ∧
    -- 2. each way's moves are in the ring of its own words
    (∀ A B : Num4, GenF Words1 (at1 p0 (TwoWays.actFirst A B))) ∧
    (∀ C D : Num4, GenF Words2 (at2 q0 (TwoWays.actSecond C D))) ∧
    -- 3. clause 28 on the grid's own words
    (∀ h : TwoWays.Joint2 → TwoWays.Joint2, GoesWith h →
      GenF (fun F => Words1 F ∨ Words2 F) (atPair p0 q0 h)) ∧
    -- 4. with the records read
    (∀ F : JField → JField, Words1 F ∨ Words2 F →
      ∃ (c : TwoWaysGrid.Ctx) (W : WordFrom TwoWaysGrid.Fr c), F = wordField W.2 ∧
        ∀ x : TwoWaysGrid.St, Executes TwoWaysGrid.step W.2 x (wordRecs W.2 x.1, F x.2) ∨ F x.2 = noField) ∧
    -- 5. clause 27 on the world's pair
    (∀ a b : Num4, TwoWays.pairOf (TwoWays.quarter a) b = TwoWays.jquarter (TwoWays.pairOf a b) ∧
      TwoWays.pairOf a (TwoWays.quarter b) = TwoWays.jquarter (TwoWays.pairOf a b)) ∧
    -- 6. the fold, derived
    (∀ (β : GaussianInt → GaussianInt → GaussianInt) (T : GaussianInt → GaussianInt),
      (∀ x y w, β (x + y) w = β x w + β y w) → (∀ z x y, β z (x + y) = β z x + β z y) →
      (∀ z w, β (iG * z) w = iG * β z w) → (∀ z w, β z (iG * w) = T (β z w)) →
      0 < (star (β 1 1) * T (β 1 1)).im → ∀ z w, β z w = β 1 1 * (z * w)) ∧
    -- 7. the world's pair is that product
    (∀ a b : Num4,
      ((⟨(TwoWays.pairOf a b).1.r, (TwoWays.pairOf a b).1.x⟩ : GaussianInt) = ⟨a.r, a.x⟩ * ⟨b.r, b.x⟩) ∧
      ((⟨(TwoWays.pairOf a b).1.y, (TwoWays.pairOf a b).1.z⟩ : GaussianInt) = ⟨a.r, a.x⟩ * ⟨b.y, b.z⟩) ∧
      ((⟨(TwoWays.pairOf a b).2.r, (TwoWays.pairOf a b).2.x⟩ : GaussianInt) = ⟨a.y, a.z⟩ * ⟨b.r, b.x⟩) ∧
      ((⟨(TwoWays.pairOf a b).2.y, (TwoWays.pairOf a b).2.z⟩ : GaussianInt) = ⟨a.y, a.z⟩ * ⟨b.y, b.z⟩)) ∧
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
    fun β T hadd1 hadd2 h1 h2 hor => read_the_same_way_round_the_pairing_is_the_product β hadd1 hadd2 h1 T h2 hor,
    the_worlds_pair_is_the_gaussian_product,
    the_first_ways_tick_on_a_pair, the_second_ways_tick_on_a_pair,
    the_first_ways_making_on_a_pair, the_second_ways_making_on_a_pair⟩

end APFSib.TheK4End
