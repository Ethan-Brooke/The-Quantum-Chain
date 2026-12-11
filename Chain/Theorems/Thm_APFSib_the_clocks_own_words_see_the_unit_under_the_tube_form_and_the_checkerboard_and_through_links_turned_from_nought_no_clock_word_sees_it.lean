/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, Sib, 2026-12-08; not gated, not reviewed)
name: APFSib_the_clocks_own_words_see_the_unit_under_the_tube_form_and_the_checkerboard_and_through_links_turned_from_nought_no_clock_word_sees_it
title: The clock's own words (pass 290, the axes in turn) see the unit under the tube form and the checkerboard,
 and through links turned from nought no clock word sees it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The builder's MSG 187 (2026-12-08 18:20 Pacific), §3: "please type the clock-word
 counterpart of row 504's statement 5 as a row: the unit at a place from the flux, on clock words", on Sib 270
 §4 (1). The author to this seat, 18:57: "ok fisrt off do those items for seeker and sib". Pass 290 (axesFrom: a
 word of n ticks in the one world runs its axes in turn). Row 501 (the hand at a place is the real part of a
 table's off corner). Row 503, statement 5 (through links turned from nought no three tables of ticks and the
 common knock have a hand). Sib 270's check file, carried here as a row.
status: PROVED as stated, about the supplied world's own run of row 492 read on words of pass 290's clock.
 Nothing is derived from the inputs.
statement: in words.
 1. Every word of the clock, (axesFrom a n) as ticks, has no making and no knock at a place: row 497's Moveless.
 2. The empty word, one tick along the first axis, and six ticks 0 1 2 0 1 2 are the clock's first 0, 1 and 6
    ticks from the phase just before the first axis.
 3. Under the tube form the six ticks take one with the axis at the origin home to (1, −3, 1, −1) and one against
    it to (−1, 1, 1, −3).
 4. So under the tube form the clock's first 0, 1 and 6 ticks, read at the origin with the axis, have hand −4.
 5. Under the checkerboard the six ticks give the same two numbers at the origin, and the same hand −4.
 6. Through links turned from nought (no flux anywhere), no three tables of clock words have a hand, at any
    place, on any side.
note: What it shows. Row 504's statement 5 has the unit at a place through its four loop tables, on axes 1 0 1 0
 and 0 1 0 1: free words, not words of the clock. On the clock's own words the same two facts hold: where there
 is no flux, no hand (6, from row 503); under the tube form and the checkerboard, a hand (4, 5). So W-04's ground
 for the unit is not a matter of free words. What is not typed: that on clock words a place sees the unit
 exactly where the flux beside it is odd, place by place, for any links, as row 501 has it for free words. By
 script (Sib 270, cyclic_hand.py) the clock words up to 24 ticks see a hand under the tube form and the
 checkerboard and none at nought or pure-gauge links. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses,
 is discharged.
-/
import Theorems.Thm_APFOne_the_occupants_knock_is_a_quarter_turn_at_its_place_so_a_word_with_it_runs_the_steps_after_it_through_links_turned_against_it_and_at_nought_links_it_gives_either_hand
import Definitions.Def_APFOne_AWaysTicksAsAWordOfTheQuarterTurnOneWorldAndTheAxesTheyRunAlong

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying
  APFOne.SibsCarryingByComplexMultiples APFOne.TheHandOfAPlace APFOne.TicksAsWords APFOne.KnockAsTurn

namespace APFSib.ClocksOwnWordsRow

/-- 1. Every word of the clock is ticks alone. -/
theorem every_clock_word_is_moveless (a : Fin 3) (n : ℕ) : Moveless ((axesFrom a n).map WorldStep.tick) := by
  intro st h
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
  exact Or.inr ⟨k, rfl⟩

/-- 2. The three words are the clock's first 0, 1 and 6 ticks. -/
theorem the_three_words_are_one_clock_run_in_turn :
    ([] : List WorldStep) = (axesFrom 2 0).map WorldStep.tick ∧
    [WorldStep.tick 0] = (axesFrom 2 1).map WorldStep.tick ∧
    [WorldStep.tick 0, .tick 1, .tick 2, .tick 0, .tick 1, .tick 2] = (axesFrom 2 6).map WorldStep.tick :=
  ⟨rfl, rfl, rfl⟩

/-- 3. Under the tube form, the six ticks at the origin. -/
theorem under_the_tube_form_the_six_ticks_at_the_origin :
    runW tubeLinks [.tick 0, .tick 1, .tick 2, .tick 0, .tick 1, .tick 2] (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩
      = ⟨1, -3, 1, -1⟩ ∧
    runW tubeLinks [.tick 0, .tick 1, .tick 2, .tick 0, .tick 1, .tick 2] (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩
      = ⟨-1, 1, 1, -3⟩ := by
  constructor <;> decide

/-- 4. Under the tube form the clock's first 0, 1 and 6 ticks have hand −4 at the origin. -/
theorem under_the_tube_form_the_clocks_own_words_have_hand_minus_four :
    hand (table tubeLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true)
      (table tubeLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true)
      (table tubeLinks [.tick 0, .tick 1, .tick 2, .tick 0, .tick 1, .tick 2] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) = -4 := by
  obtain ⟨r0, r1⟩ := under_the_tube_form_the_six_ticks_at_the_origin
  rw [the_hand_at_a_place, the_off_corner, r0, r1]
  simp [partC, toC, Complex.star_def, Complex.mul_re]
  norm_num

/-- 5. Under the checkerboard, the same six ticks at the origin. -/
theorem under_the_checkerboard_the_six_ticks_at_the_origin :
    runW cbLinks [.tick 0, .tick 1, .tick 2, .tick 0, .tick 1, .tick 2] (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩
      = ⟨1, -3, 1, -1⟩ ∧
    runW cbLinks [.tick 0, .tick 1, .tick 2, .tick 0, .tick 1, .tick 2] (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩
      = ⟨-1, 1, 1, -3⟩ := by
  constructor <;> decide

/-- 5. Under the checkerboard the clock's first 0, 1 and 6 ticks have hand −4 at the origin. -/
theorem under_the_checkerboard_the_clocks_own_words_have_hand_minus_four :
    hand (table cbLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true)
      (table cbLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true)
      (table cbLinks [.tick 0, .tick 1, .tick 2, .tick 0, .tick 1, .tick 2] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) = -4 := by
  obtain ⟨r0, r1⟩ := under_the_checkerboard_the_six_ticks_at_the_origin
  rw [the_hand_at_a_place, the_off_corner, r0, r1]
  simp [partC, toC, Complex.star_def, Complex.mul_re]
  norm_num

/-- 6. Through links turned from nought, no three tables of clock words have a hand. -/
theorem through_links_turned_from_nought_no_three_tables_of_clock_words_have_a_hand
    (g : V3 → ZMod 4) (a1 a2 a3 : Fin 3) (n1 n2 n3 : ℕ) (p q1 q2 q3 : V3) (s1 s2 s3 : Bool) :
    hand (table (linksTurned g (fun _ _ => 0)) ((axesFrom a1 n1).map WorldStep.tick) p q1 s1)
      (table (linksTurned g (fun _ _ => 0)) ((axesFrom a2 n2).map WorldStep.tick) p q2 s2)
      (table (linksTurned g (fun _ _ => 0)) ((axesFrom a3 n3).map WorldStep.tick) p q3 s3) = 0 :=
  APFOne.KnockAsTurn.through_links_turned_from_nought_no_three_tables_of_ticks_and_the_common_knock_have_a_hand g _ _ _
    (every_clock_word_is_moveless a1 n1) (every_clock_word_is_moveless a2 n2) (every_clock_word_is_moveless a3 n3)
    p q1 q2 q3 s1 s2 s3

end APFSib.ClocksOwnWordsRow
