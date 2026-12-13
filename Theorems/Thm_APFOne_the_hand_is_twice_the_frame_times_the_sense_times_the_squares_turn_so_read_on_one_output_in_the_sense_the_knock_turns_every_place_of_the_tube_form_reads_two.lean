/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-13, pass 684; research, record 196)
name: APFOne_the_hand_is_twice_the_frame_times_the_sense_times_the_squares_turn_so_read_on_one_output_in_the_sense_the_knock_turns_every_place_of_the_tube_form_reads_two
title: The hand of three tables is the frame's sign times the loop table's off corner; under the tube form the off corner
 is twice the loop's sense where the loop sees the place; every counted square turns by the knock read first axis then
 second; so read on one output with the loop in that sense, every place of the tube form reads a hand of two
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-13 15:46 Pacific: "yes. the reading is going to be that this was fixed by
 the big bang", answering this seat's question whether to type the factorization of NOTE pass 683 (the author's line of
 15:35: "The reading of the hand may be related to the fixed orientation of the raw form of the occupant"). Built on
 rows 1517 and 1518, the tables and hands of row 497, and the tube form as pass 248 typed it.
status: PROVED (standard axioms).
statement: in words. A frame is a side table and a one-tick table along the first axis: on one output (the side
 reading with the axis and the tick read one step ahead with the axis, or both against the axis and the tick read one
 step behind) or on two (the other two pairings). E1 is four ticks along the first, second, first and second axes; E2
 along the second, first, second and first.
 1. For any links, any word and any side: the hand of a frame on one output and the word's table read back at the place
    is the real part of that table's off corner; on two outputs it is minus that.
 2. Under the tube form, at every place: E1's off corner has real part 2 where it sees the place (against the axis on
    an even row, with the axis on an odd row) and 0 elsewhere; E2's has real part minus 2 where it sees the place
    (against the axis on an even column, with the axis on an odd column) and 0 elsewhere.
 3. So under the tube form every hand of these readings is 2 times the frame's sign times the loop's sense (1 for E1,
    minus 1 for E2) where the loop sees the place, and 0 elsewhere. Through the links turned over, each is reversed.
 4. Under the tube form, the turn of the square at every place, read first axis then second, is one power of i (the
    occupant's knock) on every counted square and none elsewhere; through the links turned over it is minus one power;
    under the checkerboard hands it is one power at the origin's square and minus one at the square two over.
 5. So read on one output with the loop in the sense in which every counted square turns by the knock (E1), every place
    of the tube form reads a hand of 2: some side of E1 sees it, and no reading of that kind reads any other nonzero
    hand.
note: Statements 1 to 3 are the factorization of NOTE pass 683 (hand = 2 f s phi), typed for the tube form and the links
 turned over; the checkerboard's case stays by script there. Which sense and which frame a place's hand is read in is
 not ruled here: reading (h) is teed up for the author, with his line that the sense was fixed by the big bang.
 Research row: not an installed count change (record 196). No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Theorems.Thm_APFOne_under_the_tube_form_a_move_by_an_even_step_keeps_every_table_so_every_place_reads_the_origins_hand_and_the_two_orbits_are_tied_by_readings_alone

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying APFOne.SibsCarryingByComplexMultiples

namespace APFOne.TheHandOfAPlace

/-! ### 1. The frames -/

theorem the_side_table_with_the_axis (L : Fin 3 → V3 → ZMod 4) (p : V3) :
    table L [] p p true = !![(1 : ℂ), 0; 0, 0] := by
  funext i j
  exact the_side_reading_reads_the_first_corner L p i j

theorem the_one_tick_table_read_ahead_with_the_axis (L : Fin 3 → V3 → ZMod 4) (p : V3) :
    table L [.tick 0] p (ahead 0 p) true = !![(1 : ℂ), Complex.I; -Complex.I, 1] := by
  funext i j
  exact one_tick_read_ahead_reads_i_off_the_corners L p i j

theorem the_one_tick_table_read_behind_against_the_axis (L : Fin 3 → V3 → ZMod 4) (p : V3) :
    table L [.tick 0] p (behind 0 p) false = !![(1 : ℂ), -Complex.I; Complex.I, 1] := by
  have e : ∀ v : Num4, partC false (runW L [.tick 0] (onlyAt p v) (behind 0 p)) =
      partC false (iPow (-(L 0 (behind 0 p))) (APFPaper6.MarkWorld.relay v)) := by
    intro v
    simp only [runW, tickThrough, ahead_behind, onlyAt, if_true]
    simp [partC, trueFrom, toC]
  have h1 : partC false (runW L [.tick 0] (onlyAt p ⟨1, 0, 0, 0⟩) (behind 0 p)) =
      Complex.I ^ (-(L 0 (behind 0 p))).val := by
    rw [e, partC_iPow]
    simp [partC, toC, APFPaper6.MarkWorld.relay]
  have h2 : partC false (runW L [.tick 0] (onlyAt p ⟨0, 0, 1, 0⟩) (behind 0 p)) =
      Complex.I ^ (-(L 0 (behind 0 p))).val * -Complex.I := by
    rw [e, partC_iPow]
    simp [partC, toC, APFPaper6.MarkWorld.relay]
  obtain ⟨u, hu_def⟩ : ∃ u : ℂ, u = Complex.I ^ (-(L 0 (behind 0 p))).val := ⟨_, rfl⟩
  have hu : star u * u = 1 := by rw [hu_def]; exact star_I_pow_mul _
  rw [← hu_def] at h1 h2
  have r0 : readRow L [.tick 0] p (behind 0 p) false 0 = u := h1
  have r1 : readRow L [.tick 0] p (behind 0 p) false 1 = u * -Complex.I := h2
  have hI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  funext i j
  fin_cases i <;> fin_cases j
  · show star (readRow L [.tick 0] p (behind 0 p) false 0) * readRow L [.tick 0] p (behind 0 p) false 0 = 1
    rw [r0]; exact hu
  · show star (readRow L [.tick 0] p (behind 0 p) false 0) * readRow L [.tick 0] p (behind 0 p) false 1 =
      -Complex.I
    rw [r0, r1]; linear_combination -Complex.I * hu
  · show star (readRow L [.tick 0] p (behind 0 p) false 1) * readRow L [.tick 0] p (behind 0 p) false 0 =
      Complex.I
    rw [r0, r1, star_mul', star_neg, hI]; linear_combination Complex.I * hu
  · show star (readRow L [.tick 0] p (behind 0 p) false 1) * readRow L [.tick 0] p (behind 0 p) false 1 = 1
    rw [r1, star_mul', star_neg, hI]; linear_combination (-Complex.I * Complex.I) * hu - Complex.I_sq

theorem on_two_outputs_with_the_axis_first_the_hand_is_minus_the_off_corner (E : Matrix (Fin 2) (Fin 2) ℂ)
    (h10 : E 1 0 = star (E 0 1)) (h00 : (E 0 0).im = 0) :
    hand !![(1 : ℂ), 0; 0, 0] !![(1 : ℂ), -Complex.I; Complex.I, 1] E = -(E 0 1).re := by
  simp only [hand, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, h10]
  simp [Complex.star_def, h00]

theorem on_two_outputs_against_the_axis_first_the_hand_is_minus_the_off_corner (E : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : (E 1 1).im = 0) :
    hand !![(0 : ℂ), 0; 0, 1] !![(1 : ℂ), Complex.I; -Complex.I, 1] E = -(E 0 1).re := by
  simp only [hand, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  simp [h11]

/-- 1. For any links, word and side: the hand is the frame's sign times the off corner's real part. -/
theorem the_hand_is_the_frames_sign_times_the_off_corner (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (p : V3)
    (s : Bool) :
    hand (table L [] p p true) (table L [.tick 0] p (ahead 0 p) true) (table L l p p s) = (table L l p p s 0 1).re ∧
      hand (table L [] p p false) (table L [.tick 0] p (behind 0 p) false) (table L l p p s) =
        (table L l p p s 0 1).re ∧
      hand (table L [] p p true) (table L [.tick 0] p (behind 0 p) false) (table L l p p s) =
        -(table L l p p s 0 1).re ∧
      hand (table L [] p p false) (table L [.tick 0] p (ahead 0 p) true) (table L l p p s) =
        -(table L l p p s 0 1).re := by
  obtain ⟨h10, h00⟩ := every_table_is_its_own_adjoint L l p p s
  have h11 := every_table_is_real_in_its_second_corner L l p p s
  refine ⟨against_the_two_the_hand_of_a_table_is_the_real_part_of_its_off_corner L p _ h10 h00, ?_, ?_, ?_⟩
  · rw [the_side_table_against_the_axis, the_one_tick_table_read_behind_against_the_axis]
    exact against_the_axis_the_hand_of_a_table_is_the_real_part_of_its_off_corner _ h11
  · rw [the_side_table_with_the_axis, the_one_tick_table_read_behind_against_the_axis]
    exact on_two_outputs_with_the_axis_first_the_hand_is_minus_the_off_corner _ h10 h00
  · rw [the_side_table_against_the_axis, the_one_tick_table_read_ahead_with_the_axis]
    exact on_two_outputs_against_the_axis_first_the_hand_is_minus_the_off_corner _ h11

/-! ### 2. The loops' off corners at the four corners and at every place -/

theorem an_off_corner_of_two_runs (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (p : V3) (s : Bool) (u v : Num4)
    (hu : runW L l (onlyAt p ⟨1, 0, 0, 0⟩) p = u) (hv : runW L l (onlyAt p ⟨0, 0, 1, 0⟩) p = v) :
    table L l p p s 0 1 = star (partC s u) * partC s v := by
  rw [a_table_of_two_runs L l p p s u v hu hv]
  rfl

theorem E1_at_nought_one_with :
    runW tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] (onlyAt ⟨0, 1, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 1, 0⟩ = ⟨1, -1, 0, 0⟩ := by
  decide

theorem E1_at_nought_one_against :
    runW tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] (onlyAt ⟨0, 1, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 1, 0⟩ = ⟨1, -1, 2, 0⟩ := by
  decide

theorem E1_at_one_one_with :
    runW tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] (onlyAt ⟨1, 1, 0⟩ ⟨1, 0, 0, 0⟩) ⟨1, 1, 0⟩ = ⟨1, 1, 0, 0⟩ := by
  decide

theorem E1_at_one_one_against :
    runW tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] (onlyAt ⟨1, 1, 0⟩ ⟨0, 0, 1, 0⟩) ⟨1, 1, 0⟩ = ⟨1, 1, 2, 0⟩ := by
  decide

theorem E2_at_the_origin_with :
    runW tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩ = ⟨2, 0, -1, 1⟩ := by
  decide

theorem E2_at_the_origin_against :
    runW tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩ = ⟨0, 0, 1, -1⟩ := by
  decide

theorem E1_off_corners_at_the_four_corners :
    (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true 0 1).re = 0 ∧
      (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false 0 1).re = 2 ∧
      (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ true 0 1).re = 0 ∧
      (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ false 0 1).re = 2 ∧
      (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ true 0 1).re = 2 ∧
      (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ false 0 1).re = 0 ∧
      (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨1, 1, 0⟩ ⟨1, 1, 0⟩ true 0 1).re = 2 ∧
      (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨1, 1, 0⟩ ⟨1, 1, 0⟩ false 0 1).re = 0 := by
  simp only [an_off_corner_of_two_runs _ _ _ _ _ _ E1_at_the_origin_with E1_at_the_origin_against,
    an_off_corner_of_two_runs _ _ _ _ _ _ E1_at_one_nought_with E1_at_one_nought_against,
    an_off_corner_of_two_runs _ _ _ _ _ _ E1_at_nought_one_with E1_at_nought_one_against,
    an_off_corner_of_two_runs _ _ _ _ _ _ E1_at_one_one_with E1_at_one_one_against]
  simp [partC, toC]
  norm_num

theorem E2_off_corners_at_the_four_corners :
    (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true 0 1).re = 0 ∧
      (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false 0 1).re = -2 ∧
      (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ true 0 1).re = -2 ∧
      (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ false 0 1).re = 0 ∧
      (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ true 0 1).re = 0 ∧
      (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ false 0 1).re = -2 ∧
      (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 1, 0⟩ ⟨1, 1, 0⟩ true 0 1).re = -2 ∧
      (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 1, 0⟩ ⟨1, 1, 0⟩ false 0 1).re = 0 := by
  simp only [an_off_corner_of_two_runs _ _ _ _ _ _ E2_at_the_origin_with E2_at_the_origin_against,
    an_off_corner_of_two_runs _ _ _ _ _ _ E2_at_one_nought_with E2_at_one_nought_against,
    an_off_corner_of_two_runs _ _ _ _ _ _ E2_at_nought_one_with E2_at_nought_one_against,
    an_off_corner_of_two_runs _ _ _ _ _ _ E2_at_one_one_with E2_at_one_one_against]
  simp [partC, toC]
  norm_num

theorem a_loop_table_at_a_place_is_the_table_at_its_corner (l : List WorldStep) (hl : Moveless l) (p : V3)
    (s : Bool) : table tubeLinks l p p s = table tubeLinks l ⟨p.x % 2, p.y % 2, 0⟩ ⟨p.x % 2, p.y % 2, 0⟩ s := by
  conv_lhs => rw [every_place_is_a_corner_moved_by_an_even_step p]
  exact under_the_tube_form_every_table_moved_by_an_even_step_is_the_table_here _ _ _ l hl _ _ s

/-- 2. E1's off corner at every place. -/
theorem under_the_tube_form_E1s_off_corner_at_every_place (p : V3) (s : Bool) :
    (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] p p s 0 1).re =
      if p.y % 2 = (if s then 1 else 0) then 2 else 0 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := E1_off_corners_at_the_four_corners
  rw [a_loop_table_at_a_place_is_the_table_at_its_corner _ moveless_E1]
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy <;>
    rw [hx, hy] <;> cases s <;> simp [c1, c2, c3, c4, c5, c6, c7, c8]

/-- 2. E2's off corner at every place. -/
theorem under_the_tube_form_E2s_off_corner_at_every_place (p : V3) (s : Bool) :
    (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] p p s 0 1).re =
      if p.x % 2 = (if s then 1 else 0) then -2 else 0 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := E2_off_corners_at_the_four_corners
  rw [a_loop_table_at_a_place_is_the_table_at_its_corner _ moveless_four_ticks]
  rcases Int.emod_two_eq_zero_or_one p.x with hx | hx <;> rcases Int.emod_two_eq_zero_or_one p.y with hy | hy <;>
    rw [hx, hy] <;> cases s <;> simp [c1, c2, c3, c4, c5, c6, c7, c8]

/-! ### 3. Every hand under the tube form, and through the links turned over -/

/-- 3. With E1: twice the frame's sign where E1 sees the place. -/
theorem under_the_tube_form_E1s_hand_is_twice_the_frames_sign (p : V3) (s : Bool) :
    hand (table tubeLinks [] p p true) (table tubeLinks [.tick 0] p (ahead 0 p) true)
        (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] p p s) =
        (if p.y % 2 = (if s then 1 else 0) then 2 else 0) ∧
      hand (table tubeLinks [] p p false) (table tubeLinks [.tick 0] p (behind 0 p) false)
        (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] p p s) =
        (if p.y % 2 = (if s then 1 else 0) then 2 else 0) ∧
      hand (table tubeLinks [] p p true) (table tubeLinks [.tick 0] p (behind 0 p) false)
        (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] p p s) =
        -(if p.y % 2 = (if s then 1 else 0) then 2 else 0) ∧
      hand (table tubeLinks [] p p false) (table tubeLinks [.tick 0] p (ahead 0 p) true)
        (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] p p s) =
        -(if p.y % 2 = (if s then 1 else 0) then 2 else 0) := by
  rw [← under_the_tube_form_E1s_off_corner_at_every_place p s]
  exact the_hand_is_the_frames_sign_times_the_off_corner tubeLinks _ p s

/-- 3. With E2: minus twice the frame's sign where E2 sees the place. -/
theorem under_the_tube_form_E2s_hand_is_minus_twice_the_frames_sign (p : V3) (s : Bool) :
    hand (table tubeLinks [] p p true) (table tubeLinks [.tick 0] p (ahead 0 p) true)
        (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] p p s) =
        (if p.x % 2 = (if s then 1 else 0) then -2 else 0) ∧
      hand (table tubeLinks [] p p false) (table tubeLinks [.tick 0] p (behind 0 p) false)
        (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] p p s) =
        (if p.x % 2 = (if s then 1 else 0) then -2 else 0) ∧
      hand (table tubeLinks [] p p true) (table tubeLinks [.tick 0] p (behind 0 p) false)
        (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] p p s) =
        -(if p.x % 2 = (if s then 1 else 0) then -2 else 0) ∧
      hand (table tubeLinks [] p p false) (table tubeLinks [.tick 0] p (ahead 0 p) true)
        (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] p p s) =
        -(if p.x % 2 = (if s then 1 else 0) then -2 else 0) := by
  rw [← under_the_tube_form_E2s_off_corner_at_every_place p s]
  exact the_hand_is_the_frames_sign_times_the_off_corner tubeLinks _ p s

/-- 3. Through the links turned over, the frame on one output with E1 reads minus 2 where E1 sees the place. -/
theorem through_the_tube_form_turned_over_E1s_hand_on_one_output_is_minus_two (p : V3) (s : Bool) :
    hand (table (negL tubeLinks) [] p p true) (table (negL tubeLinks) [.tick 0] p (ahead 0 p) true)
        (table (negL tubeLinks) [.tick 0, .tick 1, .tick 0, .tick 1] p p s) =
        -(if p.y % 2 = (if s then 1 else 0) then 2 else 0) := by
  rw [through_the_links_turned_over_every_hand_of_three_tables_is_reversed tubeLinks _ _ _ moveless_nil
    moveless_one_tick moveless_E1, (under_the_tube_form_E1s_hand_is_twice_the_frames_sign p s).1]

/-! ### 4. The turn of each square, read first axis then second -/

/-- 4. Under the tube form: one power of i, the knock's, on every counted square, and none elsewhere. -/
theorem under_the_tube_form_every_counted_square_turns_by_the_knock_read_first_axis_then_second (p : V3) :
    tubeLinks 0 p + tubeLinks 1 (ahead 0 p) - tubeLinks 0 (ahead 1 p) - tubeLinks 1 p =
      if p.x % 2 = 0 ∧ p.y % 2 = 0 then 1 else 0 := by
  obtain ⟨x, y, z⟩ := p
  simp only [tubeLinks, ahead]
  rcases Int.emod_two_eq_zero_or_one y with hy | hy <;> rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · simp only [hy, hx, and_true]
    rw [show (x + 1 + 1) / 2 = (x + 1) / 2 + 1 by omega]
    push_cast
    simp
  · simp only [hy, hx, and_true]
    rw [show (x + 1 + 1) / 2 = (x + 1) / 2 by omega]
    simp
  · simp [hy]
  · simp [hy]

/-- 4. Through the links turned over: minus one power on every counted square. -/
theorem through_the_tube_form_turned_over_every_counted_square_turns_by_the_reverse_knock (p : V3) :
    negL tubeLinks 0 p + negL tubeLinks 1 (ahead 0 p) - negL tubeLinks 0 (ahead 1 p) - negL tubeLinks 1 p =
      -(if p.x % 2 = 0 ∧ p.y % 2 = 0 then 1 else 0) := by
  rw [← under_the_tube_form_every_counted_square_turns_by_the_knock_read_first_axis_then_second p]
  simp only [negL]
  ring

/-- 4. Under the checkerboard hands: one power at the origin's square, minus one at the square two over. -/
theorem under_the_checkerboard_hands_the_squares_turn_one_way_and_then_the_other :
    cbLinks 0 ⟨0, 0, 0⟩ + cbLinks 1 ⟨1, 0, 0⟩ - cbLinks 0 ⟨0, 1, 0⟩ - cbLinks 1 ⟨0, 0, 0⟩ = 1 ∧
      cbLinks 0 ⟨2, 0, 0⟩ + cbLinks 1 ⟨3, 0, 0⟩ - cbLinks 0 ⟨2, 1, 0⟩ - cbLinks 1 ⟨2, 0, 0⟩ = -1 := by
  decide

/-! ### 5. On one output, in the sense the knock turns -/

/-- 5. On one output with E1, some side reads 2 at every place of the tube form. -/
theorem under_the_tube_form_on_one_output_in_the_knocks_sense_every_place_reads_two (p : V3) :
    hand (table tubeLinks [] p p true) (table tubeLinks [.tick 0] p (ahead 0 p) true)
        (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] p p (decide (p.y % 2 = 1))) = 2 ∧
      hand (table tubeLinks [] p p false) (table tubeLinks [.tick 0] p (behind 0 p) false)
        (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] p p (decide (p.y % 2 = 1))) = 2 := by
  obtain ⟨a, b, -, -⟩ := under_the_tube_form_E1s_hand_is_twice_the_frames_sign p (decide (p.y % 2 = 1))
  rw [a, b]
  rcases Int.emod_two_eq_zero_or_one p.y with h | h <;> simp [h]

/-- 5. On one output with E1, no reading of the tube form gives any nonzero hand but 2. -/
theorem under_the_tube_form_on_one_output_in_the_knocks_sense_every_hand_is_nought_or_two (p : V3) (s : Bool) :
    (hand (table tubeLinks [] p p true) (table tubeLinks [.tick 0] p (ahead 0 p) true)
        (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] p p s) = 0 ∨
      hand (table tubeLinks [] p p true) (table tubeLinks [.tick 0] p (ahead 0 p) true)
        (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] p p s) = 2) ∧
    (hand (table tubeLinks [] p p false) (table tubeLinks [.tick 0] p (behind 0 p) false)
        (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] p p s) = 0 ∨
      hand (table tubeLinks [] p p false) (table tubeLinks [.tick 0] p (behind 0 p) false)
        (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] p p s) = 2) := by
  obtain ⟨a, b, -, -⟩ := under_the_tube_form_E1s_hand_is_twice_the_frames_sign p s
  rw [a, b]
  constructor <;> split_ifs <;> simp

end APFOne.TheHandOfAPlace
