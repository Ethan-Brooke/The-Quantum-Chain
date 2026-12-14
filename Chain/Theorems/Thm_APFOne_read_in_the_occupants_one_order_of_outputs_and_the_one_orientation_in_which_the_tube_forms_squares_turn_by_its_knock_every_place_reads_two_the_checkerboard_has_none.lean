/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-13, pass 687; research, record 196)
name: APFOne_read_in_the_occupants_one_order_of_outputs_and_the_one_orientation_in_which_the_tube_forms_squares_turn_by_its_knock_every_place_reads_two_the_checkerboard_has_none
title: Read in the occupant's one order of outputs, and with the loop run in the one orientation in which the tube
 form's counted squares turn by its knock, every place reads a hand of two; run the other way round it reads minus two;
 the checkerboard has no such orientation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-13 15:54 Pacific: "we can have a short sentence on the fixed orientation of
 the raw form of the occupant added to its def - derive the rest", in place of reading (h) of the tee-up of 15:52. The
 sentence is proposed for his install (PROPOSED_DIFF of this date); this file derives the rest from what it says: the
 occupant has one order of its two outputs, the same in every occupant and in every reading of it, so its knock is one
 quarter turn at every place (the uniform iTurn and knockAt of the tree). Built on row 1519 (pass 684).
status: PROVED (standard axioms).
statement: in words. X exchanges the two outputs.
 1. The side table against the axis is the side table with the axis with its outputs exchanged; the one-tick table read
    behind against the axis is the one read ahead with the axis with its outputs exchanged.
 2. So the two frames read in one order of the outputs are each other with both tables exchanged, and the two other
    frames are one of these with one table exchanged and the other not. For any links, word and side: read in one order,
    the hand is the real part of the loop table's off corner; with one table exchanged, minus that.
 3. Under the tube form, read first axis then second, every counted square turns by one power of i, the knock; read
    second axis then first, every counted square turns by minus one power. So exactly one of the two orientations has
    every counted square turning by the knock.
 4. Under the checkerboard hands, neither orientation has every counted square turning by the knock.
 5. Under the tube form, read in one order of the outputs, with the loop run in that orientation (four ticks, first axis
    first), every place reads a hand of 2 on the side that sees it; with the loop run the other way round (second axis
    first), every place reads minus 2.
note: With the sentence, the frame is not chosen: a reading of the occupant reads its outputs in its one order, and a
 frame that changes the order on one table only is not such a reading (statement 2). The orientation is not chosen: it
 is the one the knock picks out in the world (statement 3), and the checkerboard has none (statement 4). The two loops
 read the same hand forward and backward (statement 5). Reading (h) is withdrawn. Research row: not an installed count
 change (record 196). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_hand_is_twice_the_frame_times_the_sense_times_the_squares_turn_so_read_on_one_output_in_the_sense_the_knock_turns_every_place_of_the_tube_form_reads_two

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying APFOne.SibsCarryingByComplexMultiples

namespace APFOne.TheHandOfAPlace

/-! ### 1. The exchange of the two outputs -/

/-- 1. The side table against the axis is the side table with the axis, its outputs exchanged. -/
theorem the_side_table_against_the_axis_is_the_one_with_it_exchanged (L : Fin 3 → V3 → ZMod 4) (p : V3) :
    !![(0 : ℂ), 1; 1, 0] * table L [] p p true * !![(0 : ℂ), 1; 1, 0] = table L [] p p false := by
  rw [the_side_table_with_the_axis, the_side_table_against_the_axis]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- 1. The one-tick table read behind against the axis is the one read ahead with it, its outputs exchanged. -/
theorem the_one_tick_table_behind_is_the_one_ahead_exchanged (L : Fin 3 → V3 → ZMod 4) (p : V3) :
    !![(0 : ℂ), 1; 1, 0] * table L [.tick 0] p (ahead 0 p) true * !![(0 : ℂ), 1; 1, 0] =
      table L [.tick 0] p (behind 0 p) false := by
  rw [the_one_tick_table_read_ahead_with_the_axis, the_one_tick_table_read_behind_against_the_axis]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- 2. Read in one order of the outputs the hand is the off corner; with one table exchanged, minus it. -/
theorem read_in_one_order_the_hand_is_the_off_corner_and_with_one_table_exchanged_it_is_reversed
    (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (p : V3) (s : Bool) :
    hand (table L [] p p true) (table L [.tick 0] p (ahead 0 p) true) (table L l p p s) =
        (table L l p p s 0 1).re ∧
      hand (!![(0 : ℂ), 1; 1, 0] * table L [] p p true * !![(0 : ℂ), 1; 1, 0])
        (!![(0 : ℂ), 1; 1, 0] * table L [.tick 0] p (ahead 0 p) true * !![(0 : ℂ), 1; 1, 0]) (table L l p p s) =
        (table L l p p s 0 1).re ∧
      hand (table L [] p p true)
        (!![(0 : ℂ), 1; 1, 0] * table L [.tick 0] p (ahead 0 p) true * !![(0 : ℂ), 1; 1, 0]) (table L l p p s) =
        -(table L l p p s 0 1).re ∧
      hand (!![(0 : ℂ), 1; 1, 0] * table L [] p p true * !![(0 : ℂ), 1; 1, 0])
        (table L [.tick 0] p (ahead 0 p) true) (table L l p p s) =
        -(table L l p p s 0 1).re := by
  rw [the_side_table_against_the_axis_is_the_one_with_it_exchanged, the_one_tick_table_behind_is_the_one_ahead_exchanged]
  exact the_hand_is_the_frames_sign_times_the_off_corner L l p s

/-! ### 2. The orientation the knock picks out -/

/-- 3. Under the tube form, read second axis then first, every counted square turns by the reverse knock. -/
theorem under_the_tube_form_read_second_axis_then_first_every_counted_square_turns_by_the_reverse_knock (p : V3) :
    tubeLinks 1 p + tubeLinks 0 (ahead 1 p) - tubeLinks 1 (ahead 0 p) - tubeLinks 0 p =
      -(if p.x % 2 = 0 ∧ p.y % 2 = 0 then 1 else 0) := by
  rw [← under_the_tube_form_every_counted_square_turns_by_the_knock_read_first_axis_then_second p]
  ring

/-- 3. Under the tube form exactly one of the two orientations turns every counted square by the knock. -/
theorem under_the_tube_form_exactly_one_orientation_turns_every_counted_square_by_the_knock :
    (∀ p : V3, p.x % 2 = 0 → p.y % 2 = 0 →
        tubeLinks 0 p + tubeLinks 1 (ahead 0 p) - tubeLinks 0 (ahead 1 p) - tubeLinks 1 p = 1) ∧
      ¬ (∀ p : V3, p.x % 2 = 0 → p.y % 2 = 0 →
        tubeLinks 1 p + tubeLinks 0 (ahead 1 p) - tubeLinks 1 (ahead 0 p) - tubeLinks 0 p = 1) := by
  refine ⟨fun p hx hy => ?_, fun h => ?_⟩
  · rw [under_the_tube_form_every_counted_square_turns_by_the_knock_read_first_axis_then_second p, if_pos ⟨hx, hy⟩]
  · have h0 := h ⟨0, 0, 0⟩ (by decide) (by decide)
    revert h0
    decide

/-- 4. Under the checkerboard hands neither orientation turns every counted square by the knock. -/
theorem under_the_checkerboard_hands_no_orientation_turns_every_counted_square_by_the_knock :
    ¬ (∀ p : V3, p.x % 2 = 0 → p.y % 2 = 0 →
        cbLinks 0 p + cbLinks 1 (ahead 0 p) - cbLinks 0 (ahead 1 p) - cbLinks 1 p = 1) ∧
      ¬ (∀ p : V3, p.x % 2 = 0 → p.y % 2 = 0 →
        cbLinks 1 p + cbLinks 0 (ahead 1 p) - cbLinks 1 (ahead 0 p) - cbLinks 0 p = 1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := h ⟨2, 0, 0⟩ (by decide) (by decide)
    revert h2
    decide
  · have h0 := h ⟨0, 0, 0⟩ (by decide) (by decide)
    revert h0
    decide

/-! ### 3. Every place, forward and backward -/

/-- 5. Read in one order, the loop run in the knock's orientation reads 2 at every place, run backward minus 2. -/
theorem under_the_tube_form_read_in_one_order_every_place_reads_two_forward_and_minus_two_backward (p : V3) :
    hand (table tubeLinks [] p p true) (table tubeLinks [.tick 0] p (ahead 0 p) true)
        (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] p p (decide (p.y % 2 = 1))) = 2 ∧
      hand (table tubeLinks [] p p true) (table tubeLinks [.tick 0] p (ahead 0 p) true)
        (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] p p (decide (p.x % 2 = 1))) = -2 := by
  refine ⟨(under_the_tube_form_on_one_output_in_the_knocks_sense_every_place_reads_two p).1, ?_⟩
  rw [(under_the_tube_form_E2s_hand_is_minus_twice_the_frames_sign p _).1]
  rcases Int.emod_two_eq_zero_or_one p.x with h | h <;> simp [h]

end APFOne.TheHandOfAPlace
