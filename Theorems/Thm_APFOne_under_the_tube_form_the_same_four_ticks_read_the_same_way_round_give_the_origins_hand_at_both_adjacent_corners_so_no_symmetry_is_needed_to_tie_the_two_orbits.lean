/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-13, pass 677; research, record 196)
name: APFOne_under_the_tube_form_the_same_four_ticks_read_the_same_way_round_give_the_origins_hand_at_both_adjacent_corners_so_no_symmetry_is_needed_to_tie_the_two_orbits
title: Under the tube form, the same four ticks read back the same way round give the same three tables at the origin and
 at each adjacent corner of its counted square, so every real map carrying them sends i to i; the established words
 alone see no hand at (1, 0, 0)
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-13 14:43 Pacific: "So some archiving, then a physics lit review on this
 question, we need to derive the answer", on clause 27 across the two orbits of the four corners (passes 650, 671 and
 674: no symmetry of the world takes the origin's corner to an adjacent one). Built on the tables and hands of row 497,
 the word-made unit and the real maps of pass 464, and the tube form as pass 248 typed it.
status: PROVED (standard axioms).
statement: in words. Write E2 for four ticks along the second, first, second and first axes (the words of pass 464),
 and E1 for four ticks along the first, second, first and second axes. At a place p the three tables are the side
 reading at p, one tick along the first axis read one step ahead, and the four ticks read back at p against the axis.
 1. Under the tube form the three tables made with E1 at the origin are the three made with E1 at (1, 0, 0).
 2. The three tables made with E2 at the origin are the three made with E2 at (0, 1, 0).
 3. Their hands are 2 with E1 and minus 2 with E2, at the origin and at the adjacent corner alike.
 4. So every real algebra map carrying the origin's three E1 tables to those at (1, 0, 0) sends i to i, and every one
    carrying the origin's three E2 tables to those at (0, 1, 0) sends i to i; the identity is such a map in each case.
 5. With E2 the hand at (1, 0, 0) is nought, and no real algebra map carries the origin's three E2 tables to those at
    (1, 0, 0). The established words alone cannot compare the origin's hand with that adjacent corner; E1 can.
note: (1, 0, 0) and (0, 1, 0) are the two adjacent corners of the origin's counted square; (1, 1, 0) is tied to the origin
 by pass 650. The tie here is the same list of ticks read on the same side at both places: no map of places is used.
 The tables are unchanged by a turn at each place, so the tie reads only the loop count round the counted square that
 each word encloses. Which reading a place's hand is to be read from is not ruled here (record 135 (a): each place's
 unit from its own words). Research row: not an installed count change (record 196). No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any
 of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_word_made_unit_is_three_times_the_hand_times_i_so_a_real_map_carrying_the_words_one_cell_over_sends_i_to_minus_i_under_the_checkerboard_and_to_i_under_the_tube_form

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying APFOne.SibsCarryingByComplexMultiples

namespace APFOne.TheHandOfAPlace

/-! ### 1. The runs, read at the corners -/

theorem E1_at_the_origin_with :
    runW tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩ = ⟨2, 0, 1, 1⟩ := by
  decide

theorem E1_at_the_origin_against :
    runW tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩ = ⟨0, 0, 1, 1⟩ := by
  decide

theorem E1_at_one_nought_with :
    runW tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] (onlyAt ⟨1, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨1, 0, 0⟩ = ⟨2, 0, 1, -1⟩ := by
  decide

theorem E1_at_one_nought_against :
    runW tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] (onlyAt ⟨1, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨1, 0, 0⟩ = ⟨0, 0, 1, -1⟩ := by
  decide

theorem E2_at_nought_one_with :
    runW tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨0, 1, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 1, 0⟩ = ⟨2, 0, -1, -1⟩ := by
  decide

theorem E2_at_nought_one_against :
    runW tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨0, 1, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 1, 0⟩ = ⟨0, 0, 1, 1⟩ := by
  decide

theorem E2_at_one_nought_with :
    runW tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨1, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨1, 0, 0⟩ = ⟨1, 1, 0, 0⟩ := by
  decide

theorem E2_at_one_nought_against :
    runW tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨1, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨1, 0, 0⟩ = ⟨-1, -1, 2, 0⟩ := by
  decide

/-! ### 2. The tables -/

theorem a_table_read_against_the_axis (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (p : V3) (u v : Num4)
    (hu : runW L l (onlyAt p ⟨1, 0, 0, 0⟩) p = u) (hv : runW L l (onlyAt p ⟨0, 0, 1, 0⟩) p = v) :
    table L l p p false = fun i j => star (![partC false u, partC false v] i) * ![partC false u, partC false v] j := by
  funext i j
  simp only [table, readRow, hu, hv]

theorem the_side_tables_agree (L : Fin 3 → V3 → ZMod 4) (p q : V3) : table L [] p p true = table L [] q q true := by
  funext i j
  rw [the_side_reading_reads_the_first_corner, the_side_reading_reads_the_first_corner]

theorem the_one_tick_tables_agree (L : Fin 3 → V3 → ZMod 4) (p q : V3) :
    table L [.tick 0] p (ahead 0 p) true = table L [.tick 0] q (ahead 0 q) true := by
  funext i j
  rw [one_tick_read_ahead_reads_i_off_the_corners, one_tick_read_ahead_reads_i_off_the_corners]

/-- 1. The E1 table at the origin is the E1 table at (1, 0, 0). -/
theorem under_the_tube_form_the_E1_table_at_the_origin_is_the_E1_table_at_one_nought :
    table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false =
      table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ false := by
  rw [a_table_read_against_the_axis _ _ _ _ _ E1_at_the_origin_with E1_at_the_origin_against,
    a_table_read_against_the_axis _ _ _ _ _ E1_at_one_nought_with E1_at_one_nought_against]
  funext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [partC, toC]

/-- 2. The E2 table at the origin is the E2 table at (0, 1, 0). -/
theorem under_the_tube_form_the_E2_table_at_the_origin_is_the_E2_table_at_nought_one :
    table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false =
      table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ false := by
  rw [a_table_read_against_the_axis _ _ _ _ _ under_the_tube_form_four_ticks_carry_the_part_with_the_axis_to
      under_the_tube_form_four_ticks_carry_the_part_against_the_axis_to,
    a_table_read_against_the_axis _ _ _ _ _ E2_at_nought_one_with E2_at_nought_one_against]
  funext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [partC, toC]

/-! ### 3. The hands -/

theorem the_E1_table_at_the_origin_has_off_corner_two :
    table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false 0 1 = 2 := by
  rw [a_table_read_against_the_axis _ _ _ _ _ E1_at_the_origin_with E1_at_the_origin_against]
  apply Complex.ext
  · simp [partC, toC]
    norm_num
  · simp [partC, toC]

theorem the_E2_table_at_one_nought_has_off_corner_nought :
    table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ false 0 1 = 0 := by
  rw [a_table_read_against_the_axis _ _ _ _ _ E2_at_one_nought_with E2_at_one_nought_against]
  apply Complex.ext <;> simp [partC, toC]

/-- 3. The hand of the E1 tables is 2 at the origin and at (1, 0, 0). -/
theorem under_the_tube_form_the_E1_hand_is_two_at_the_origin_and_at_one_nought :
    hand (table tubeLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) (table tubeLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true)
        (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false) = 2 ∧
      hand (table tubeLinks [] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ true) (table tubeLinks [.tick 0] ⟨1, 0, 0⟩ (ahead 0 ⟨1, 0, 0⟩) true)
        (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ false) = 2 := by
  obtain ⟨h10, h00⟩ := every_table_is_its_own_adjoint tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨0, 0, 0⟩
    ⟨0, 0, 0⟩ false
  have h0 : hand (table tubeLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true)
      (table tubeLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true)
      (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false) = 2 := by
    rw [against_the_two_the_hand_of_a_table_is_the_real_part_of_its_off_corner _ _ _ h10 h00,
      the_E1_table_at_the_origin_has_off_corner_two]
    simp
  refine ⟨h0, ?_⟩
  rw [the_side_tables_agree tubeLinks ⟨1, 0, 0⟩ ⟨0, 0, 0⟩, the_one_tick_tables_agree tubeLinks ⟨1, 0, 0⟩ ⟨0, 0, 0⟩,
    ← under_the_tube_form_the_E1_table_at_the_origin_is_the_E1_table_at_one_nought]
  exact h0

/-- 3. The hand of the E2 tables is minus 2 at (0, 1, 0), as at the origin. -/
theorem under_the_tube_form_the_E2_hand_is_minus_two_at_nought_one :
    hand (table tubeLinks [] ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ true) (table tubeLinks [.tick 0] ⟨0, 1, 0⟩ (ahead 0 ⟨0, 1, 0⟩) true)
      (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ false) = -2 := by
  rw [the_side_tables_agree tubeLinks ⟨0, 1, 0⟩ ⟨0, 0, 0⟩, the_one_tick_tables_agree tubeLinks ⟨0, 1, 0⟩ ⟨0, 0, 0⟩,
    ← under_the_tube_form_the_E2_table_at_the_origin_is_the_E2_table_at_nought_one]
  exact under_the_tube_form_the_three_have_hand_minus_two_at_the_origin_and_one_cell_over.1

/-- 5. The hand of the E2 tables at (1, 0, 0) is nought. -/
theorem under_the_tube_form_the_E2_hand_at_one_nought_is_nought :
    hand (table tubeLinks [] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ true) (table tubeLinks [.tick 0] ⟨1, 0, 0⟩ (ahead 0 ⟨1, 0, 0⟩) true)
      (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ false) = 0 := by
  obtain ⟨h10, h00⟩ := every_table_is_its_own_adjoint tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 0, 0⟩
    ⟨1, 0, 0⟩ false
  rw [against_the_two_the_hand_of_a_table_is_the_real_part_of_its_off_corner _ _ _ h10 h00,
    the_E2_table_at_one_nought_has_off_corner_nought]
  simp

/-! ### 4. Real maps -/

theorem the_trace_parts_agree_when_the_tables_do (A A' : Matrix (Fin 2) (Fin 2) ℂ) (h : A = A') :
    (A 0 0 + A 1 1).re = (A' 0 0 + A' 1 1).re := by
  rw [h]

theorem a_real_map_with_equal_nonzero_hands_sends_i_to_i
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (h : ℝ) (hh : h ≠ 0)
    (e : (3 * h) • φ iOne = (3 * h) • iOne) : φ iOne = iOne := by
  have h3 : (3 * h) ≠ 0 := mul_ne_zero (by norm_num) hh
  have e2 := congrArg (fun M => (3 * h)⁻¹ • M) e
  simp only [smul_smul, inv_mul_cancel₀ h3, one_smul] at e2
  exact e2

/-- 4. Every real map carrying the origin's three E1 tables to those at (1, 0, 0) sends i to i. -/
theorem under_the_tube_form_every_real_map_carrying_the_origins_E1_words_to_those_at_one_nought_sends_i_to_i
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hZ : φ (table tubeLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) = table tubeLinks [] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ true)
    (hY : φ (table tubeLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true) =
      table tubeLinks [.tick 0] ⟨1, 0, 0⟩ (ahead 0 ⟨1, 0, 0⟩) true)
    (hE : φ (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false) =
      table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ false) :
    φ iOne = iOne := by
  have T := fun (l : List WorldStep) (p q : V3) (s : Bool) => every_table_is_its_own_adjoint tubeLinks l p q s
  have R := fun (l : List WorldStep) (p q : V3) (s : Bool) => every_table_is_real_in_its_second_corner tubeLinks l p q s
  have e := a_real_map_carrying_three_tables_to_three_sends_i_by_the_ratio_of_their_hands φ _ _ _ _ _ _
    (T [] _ _ _).1 (T [] _ _ _).2 (R [] _ _ _) (T [.tick 0] _ _ _).1 (T [.tick 0] _ _ _).2 (R [.tick 0] _ _ _)
    (T [.tick 0, .tick 1, .tick 0, .tick 1] _ _ _).1 (T [.tick 0, .tick 1, .tick 0, .tick 1] _ _ _).2
    (R [.tick 0, .tick 1, .tick 0, .tick 1] _ _ _)
    (T [] _ _ _).1 (T [] _ _ _).2 (R [] _ _ _) (T [.tick 0] _ _ _).1 (T [.tick 0] _ _ _).2 (R [.tick 0] _ _ _)
    (T [.tick 0, .tick 1, .tick 0, .tick 1] _ _ _).1 (T [.tick 0, .tick 1, .tick 0, .tick 1] _ _ _).2
    (R [.tick 0, .tick 1, .tick 0, .tick 1] _ _ _)
    hZ hY hE
    (the_trace_parts_agree_when_the_tables_do _ _ (the_side_tables_agree tubeLinks _ _))
    (the_trace_parts_agree_when_the_tables_do _ _ (the_one_tick_tables_agree tubeLinks _ _))
    (the_trace_parts_agree_when_the_tables_do _ _
      under_the_tube_form_the_E1_table_at_the_origin_is_the_E1_table_at_one_nought)
  obtain ⟨h0, h1⟩ := under_the_tube_form_the_E1_hand_is_two_at_the_origin_and_at_one_nought
  rw [h0, h1] at e
  exact a_real_map_with_equal_nonzero_hands_sends_i_to_i φ 2 (by norm_num) e

/-- 4. Every real map carrying the origin's three E2 tables to those at (0, 1, 0) sends i to i. -/
theorem under_the_tube_form_every_real_map_carrying_the_origins_E2_words_to_those_at_nought_one_sends_i_to_i
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hZ : φ (table tubeLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) = table tubeLinks [] ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ true)
    (hY : φ (table tubeLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true) =
      table tubeLinks [.tick 0] ⟨0, 1, 0⟩ (ahead 0 ⟨0, 1, 0⟩) true)
    (hE : φ (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false) =
      table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ false) :
    φ iOne = iOne := by
  have T := fun (l : List WorldStep) (p q : V3) (s : Bool) => every_table_is_its_own_adjoint tubeLinks l p q s
  have R := fun (l : List WorldStep) (p q : V3) (s : Bool) => every_table_is_real_in_its_second_corner tubeLinks l p q s
  have e := a_real_map_carrying_three_tables_to_three_sends_i_by_the_ratio_of_their_hands φ _ _ _ _ _ _
    (T [] _ _ _).1 (T [] _ _ _).2 (R [] _ _ _) (T [.tick 0] _ _ _).1 (T [.tick 0] _ _ _).2 (R [.tick 0] _ _ _)
    (T [.tick 1, .tick 0, .tick 1, .tick 0] _ _ _).1 (T [.tick 1, .tick 0, .tick 1, .tick 0] _ _ _).2
    (R [.tick 1, .tick 0, .tick 1, .tick 0] _ _ _)
    (T [] _ _ _).1 (T [] _ _ _).2 (R [] _ _ _) (T [.tick 0] _ _ _).1 (T [.tick 0] _ _ _).2 (R [.tick 0] _ _ _)
    (T [.tick 1, .tick 0, .tick 1, .tick 0] _ _ _).1 (T [.tick 1, .tick 0, .tick 1, .tick 0] _ _ _).2
    (R [.tick 1, .tick 0, .tick 1, .tick 0] _ _ _)
    hZ hY hE
    (the_trace_parts_agree_when_the_tables_do _ _ (the_side_tables_agree tubeLinks _ _))
    (the_trace_parts_agree_when_the_tables_do _ _ (the_one_tick_tables_agree tubeLinks _ _))
    (the_trace_parts_agree_when_the_tables_do _ _
      under_the_tube_form_the_E2_table_at_the_origin_is_the_E2_table_at_nought_one)
  rw [under_the_tube_form_the_three_have_hand_minus_two_at_the_origin_and_one_cell_over.1,
    under_the_tube_form_the_E2_hand_is_minus_two_at_nought_one] at e
  exact a_real_map_with_equal_nonzero_hands_sends_i_to_i φ (-2) (by norm_num) e

/-- 4. The identity carries the origin's three E1 tables to those at (1, 0, 0), and its three E2 tables to those at
(0, 1, 0). -/
theorem under_the_tube_form_the_identity_carries_the_origins_words_to_both_adjacent_corners :
    table tubeLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true = table tubeLinks [] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ true ∧
      table tubeLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true =
        table tubeLinks [.tick 0] ⟨1, 0, 0⟩ (ahead 0 ⟨1, 0, 0⟩) true ∧
      table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false =
        table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ false ∧
      table tubeLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true = table tubeLinks [] ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ true ∧
      table tubeLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true =
        table tubeLinks [.tick 0] ⟨0, 1, 0⟩ (ahead 0 ⟨0, 1, 0⟩) true ∧
      table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false =
        table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ false :=
  ⟨the_side_tables_agree _ _ _, the_one_tick_tables_agree _ _ _,
    under_the_tube_form_the_E1_table_at_the_origin_is_the_E1_table_at_one_nought,
    the_side_tables_agree _ _ _, the_one_tick_tables_agree _ _ _,
    under_the_tube_form_the_E2_table_at_the_origin_is_the_E2_table_at_nought_one⟩

theorem i_times_i_is_minus_one : iOne * iOne = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [iOne, Matrix.mul_apply, Fin.sum_univ_two]

/-- 5. No real map carries the origin's three E2 tables to those at (1, 0, 0). -/
theorem under_the_tube_form_no_real_map_carries_the_origins_E2_words_to_those_at_one_nought :
    ¬ ∃ φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      φ (table tubeLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true) = table tubeLinks [] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ true ∧
      φ (table tubeLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true) =
        table tubeLinks [.tick 0] ⟨1, 0, 0⟩ (ahead 0 ⟨1, 0, 0⟩) true ∧
      φ (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false) =
        table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ false := by
  rintro ⟨φ, hZ, hY, hE⟩
  have T := fun (l : List WorldStep) (p q : V3) (s : Bool) => every_table_is_its_own_adjoint tubeLinks l p q s
  have R := fun (l : List WorldStep) (p q : V3) (s : Bool) => every_table_is_real_in_its_second_corner tubeLinks l p q s
  have tE : (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false 0 0 +
      table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false 1 1).re =
      (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ false 0 0 +
      table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ false 1 1).re := by
    rw [a_table_read_against_the_axis _ _ _ _ _ under_the_tube_form_four_ticks_carry_the_part_with_the_axis_to
        under_the_tube_form_four_ticks_carry_the_part_against_the_axis_to,
      a_table_read_against_the_axis _ _ _ _ _ E2_at_one_nought_with E2_at_one_nought_against]
    simp [partC, toC]
    norm_num
  have e := a_real_map_carrying_three_tables_to_three_sends_i_by_the_ratio_of_their_hands φ _ _ _ _ _ _
    (T [] _ _ _).1 (T [] _ _ _).2 (R [] _ _ _) (T [.tick 0] _ _ _).1 (T [.tick 0] _ _ _).2 (R [.tick 0] _ _ _)
    (T [.tick 1, .tick 0, .tick 1, .tick 0] _ _ _).1 (T [.tick 1, .tick 0, .tick 1, .tick 0] _ _ _).2
    (R [.tick 1, .tick 0, .tick 1, .tick 0] _ _ _)
    (T [] _ _ _).1 (T [] _ _ _).2 (R [] _ _ _) (T [.tick 0] _ _ _).1 (T [.tick 0] _ _ _).2 (R [.tick 0] _ _ _)
    (T [.tick 1, .tick 0, .tick 1, .tick 0] _ _ _).1 (T [.tick 1, .tick 0, .tick 1, .tick 0] _ _ _).2
    (R [.tick 1, .tick 0, .tick 1, .tick 0] _ _ _)
    hZ hY hE
    (the_trace_parts_agree_when_the_tables_do _ _ (the_side_tables_agree tubeLinks _ _))
    (the_trace_parts_agree_when_the_tables_do _ _ (the_one_tick_tables_agree tubeLinks _ _)) tE
  rw [under_the_tube_form_the_three_have_hand_minus_two_at_the_origin_and_one_cell_over.1,
    under_the_tube_form_the_E2_hand_at_one_nought_is_nought] at e
  have e0 : φ iOne = 0 := by
    have e2 := congrArg (fun M => (-(1 / 6) : ℝ) • M) e
    simp only [smul_smul] at e2
    norm_num at e2
    exact e2
  have hsq := congrArg φ i_times_i_is_minus_one
  rw [map_mul, e0, zero_mul, map_neg, map_one] at hsq
  have h00 := congrFun (congrFun hsq 0) 0
  simp at h00

end APFOne.TheHandOfAPlace
