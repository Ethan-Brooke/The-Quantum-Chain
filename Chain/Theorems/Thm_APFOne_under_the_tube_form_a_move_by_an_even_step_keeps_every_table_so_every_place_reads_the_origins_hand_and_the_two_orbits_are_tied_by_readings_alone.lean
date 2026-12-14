/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-13, pass 680; research, record 196)
name: APFOne_under_the_tube_form_a_move_by_an_even_step_keeps_every_table_so_every_place_reads_the_origins_hand_and_the_two_orbits_are_tied_by_readings_alone
title: Under the tube form, a move by an even step along the first two axes and any step along the third keeps every
 table of a word of ticks; so at every place the readings that see it give the origin's hand, and every real map carrying
 one place's tables to another's under one reading sends i to i
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-13 15:13 Pacific: "Boom. - let's finish this", on MSG builder 383 and the
 REVIEW of 15:07, whose section 5 named the two pieces left: the move by two along the first axis, so that every place
 follows, and the two readings against the axis at (1, 0, 0) and (1, 1, 0), so that the inversion is not needed. Built
 on pass 677 (row 1517), the tables and hands of row 497, the real maps of pass 464, Sib's tick through turned links,
 and the tube form as pass 248 typed it. Statements 1 and 2 are Sib's of 2026-11-28 (APFSib.CountEverywhere:
 overlap_turn, tube_pull_even), there for the overlaps of rows through APFOne.TubeForm; they are typed again here for
 the tables and the links the hand files read, so that the hands can be moved.
status: PROVED (standard axioms).
statement: in words. E1 is four ticks along the first, second, first and second axes, E2 four ticks along the second,
 first, second and first axes. Three readings: A, the side reading with the axis, one tick along the first axis read one
 step ahead with the axis, and E1 read back against the axis; B, the same with E2; C, the side reading against the axis,
 one tick along the first axis read one step behind against the axis, and E2 read back with the axis.
 1. A turn at each place, with the links turned to match, leaves every table of a word of ticks and knocks.
 2. The tube form read from places moved by (2m, 2n, c) is the tube form turned by m times the count of row pairs; so
    every table of a word of ticks at a place moved so is the table there.
 3. Every place is a corner of the origin's counted square moved by such a step.
 4. Reading A at every place on an even row gives the origin's tables; reading B at every place on an even column gives
    the origin's; reading C at every place on an odd column gives the tables at (1, 0, 0), and those at (1, 1, 0) are
    the same.
 5. The hands: A gives 2 at every place on an even row; B gives minus 2 at every place on an even column; C gives minus
    2 at every place on an odd column. Every place is seen by B or by C, and the origin and (1, 0, 0) are both seen by A.
 6. For any two places seen by one reading, every real algebra map carrying the first place's three tables to the
    second's sends i to i.
note: With statement 5 the hands are tied across the two orbits by readings alone: the origin to (1, 0, 0) by A, the
 even columns by B, the odd columns by C. No map of places is used and the inversion of pass 650 is not needed. Which
 reading a place's hand is to be read from is not ruled here (record 135 (a)). Research row: not an installed count
 change (record 196). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_under_the_tube_form_the_same_four_ticks_read_the_same_way_round_give_the_origins_hand_at_both_adjacent_corners_so_no_symmetry_is_needed_to_tie_the_two_orbits
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying APFOne.SibsCarryingByComplexMultiples

namespace APFOne.TheHandOfAPlace

/-! ### 1. A turn at each place -/

theorem run_turned (g : V3 → ZMod 4) (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (hl : Moveless l) :
    ∀ ψ : V3 → Num4, runW (fun k => turnLinks k g (L k)) l (turnAtEach g ψ) = turnAtEach g (runW L l ψ) := by
  induction l with
  | nil => intro ψ; rfl
  | cons st l ih =>
    intro ψ
    have ht := ih (moveless_tail st l hl)
    rcases hl st List.mem_cons_self with h | ⟨k, h⟩
    · subst h
      have e : (fun p => iTurn (turnAtEach g ψ p)) = turnAtEach g (fun p => iTurn (ψ p)) := by
        funext p
        show iPow 1 (iPow (g p) (ψ p)) = iPow (g p) (iPow 1 (ψ p))
        rw [← iPow_add, ← iPow_add, add_comm]
      simp only [runW]
      rw [e, ht]
    · subst h
      simp only [runW]
      rw [the_tick_through_turned_links_carries_a_quarter_turn_made_place_by_place, ht]

theorem onlyAt_as_turned (g : V3 → ZMod 4) (p : V3) (v : Num4) :
    onlyAt p v = turnAtEach g (onlyAt p (iPow (-(g p)) v)) := by
  funext x
  by_cases h : x = p
  · subst h
    simp only [turnAtEach, onlyAt, if_true]
    rw [← iPow_add, add_neg_cancel, iPow_zero]
  · simp only [turnAtEach, onlyAt, h, if_false, iPow_zero_num]

theorem run_common_turn (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (hl : Moveless l) (n : ZMod 4) (p q : V3)
    (v : Num4) : runW L l (onlyAt p (iPow n v)) q = iPow n (runW L l (onlyAt p v) q) := by
  have e : onlyAt p (iPow n v) = turnAtEach (fun _ => n) (onlyAt p v) := by
    funext x
    by_cases h : x = p
    · subst h
      simp only [turnAtEach, onlyAt, if_true]
    · simp only [turnAtEach, onlyAt, h, if_false, iPow_zero_num]
  have r := run_turned (fun _ => n) L l hl (onlyAt p v)
  have hL : (fun k => turnLinks k (fun _ : V3 => n) (L k)) = L := by
    funext k
    exact turnLinks_const k n (L k)
  rw [hL] at r
  rw [e, r]
  rfl

theorem star_phase_mul (a b : ℕ) (x y : ℂ) :
    star (Complex.I ^ a * (Complex.I ^ b * x)) * (Complex.I ^ a * (Complex.I ^ b * y)) = star x * y := by
  rw [star_mul', star_mul']
  calc star (Complex.I ^ a) * (star (Complex.I ^ b) * star x) * (Complex.I ^ a * (Complex.I ^ b * y))
      = (star (Complex.I ^ a) * Complex.I ^ a) * (star (Complex.I ^ b) * Complex.I ^ b) * (star x * y) := by ring
    _ = star x * y := by rw [star_I_pow_mul, star_I_pow_mul]; ring

/-- 1. A turn at each place, with the links turned to match, leaves every table of a word of ticks and knocks. -/
theorem a_turn_at_each_place_leaves_every_table (g : V3 → ZMod 4) (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep)
    (hl : Moveless l) (p q : V3) (s : Bool) :
    table (fun k => turnLinks k g (L k)) l p q s = table L l p q s := by
  have key : ∀ v : Num4, runW (fun k => turnLinks k g (L k)) l (onlyAt p v) q =
      iPow (g q) (iPow (-(g p)) (runW L l (onlyAt p v) q)) := by
    intro v
    have e1 : runW (fun k => turnLinks k g (L k)) l (onlyAt p v) q =
        iPow (g q) (runW L l (onlyAt p (iPow (-(g p)) v)) q) := by
      conv_lhs => rw [onlyAt_as_turned g p v]
      rw [run_turned g L l hl]
      rfl
    rw [e1, run_common_turn L l hl]
  funext i j
  simp only [table, readRow, key, partC_iPow]
  fin_cases i <;> fin_cases j <;> exact star_phase_mul _ _ _ _

/-! ### 2. A move by an even step -/

theorem the_tube_form_read_from_places_moved_by_an_even_step_is_a_turn_of_it (m n c : ℤ) :
    pullL ⟨2 * m, 2 * n, c⟩ tubeLinks =
      fun k => turnLinks k (fun p : V3 => ((m * ((p.y + 1) / 2) : ℤ) : ZMod 4)) (tubeLinks k) := by
  funext k q
  obtain ⟨x, y, z⟩ := q
  fin_cases k
  · simp [pullL, tubeLinks, turnLinks, shiftV, ahead]
  · simp only [pullL, tubeLinks, turnLinks, shiftV, ahead]
    rcases Int.emod_two_eq_zero_or_one y with h | h
    · have h' : (y + 2 * n) % 2 = 0 := by omega
      simp only [h, h', and_true]
      rw [show (x + 2 * m + 1) / 2 = (x + 1) / 2 + m by omega, show (y + 1 + 1) / 2 = (y + 1) / 2 + 1 by omega]
      push_cast
      ring
    · have h' : ¬ (y + 2 * n) % 2 = 0 := by omega
      have h0 : ¬ y % 2 = 0 := by omega
      simp only [h', h0, and_false, if_false]
      rw [show (y + 1 + 1) / 2 = (y + 1) / 2 by omega]
      ring
  · simp [pullL, tubeLinks, turnLinks, shiftV, ahead]

/-- 2. Every table of a word of ticks at a place moved by (2m, 2n, c) is the table there. -/
theorem under_the_tube_form_every_table_moved_by_an_even_step_is_the_table_here (m n c : ℤ) (l : List WorldStep)
    (hl : Moveless l) (p q : V3) (s : Bool) :
    table tubeLinks l (shiftV p ⟨2 * m, 2 * n, c⟩) (shiftV q ⟨2 * m, 2 * n, c⟩) s = table tubeLinks l p q s := by
  rw [a_place_moved_reads_what_the_links_read_from_moved_places_read tubeLinks l hl,
    the_tube_form_read_from_places_moved_by_an_even_step_is_a_turn_of_it,
    a_turn_at_each_place_leaves_every_table _ _ l hl]

/-- 3. Every place is a corner of the origin's counted square moved by an even step. -/
theorem every_place_is_a_corner_moved_by_an_even_step (p : V3) :
    p = shiftV ⟨p.x % 2, p.y % 2, 0⟩ ⟨2 * (p.x / 2), 2 * (p.y / 2), p.z⟩ := by
  obtain ⟨x, y, z⟩ := p
  simp only [shiftV, V3.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem moveless_E1 : Moveless [.tick 0, .tick 1, .tick 0, .tick 1] := moveless_ticks [0, 1, 0, 1]

/-! ### 3. The third reading at the corners (1, 0, 0) and (1, 1, 0) -/

theorem a_table_of_two_runs (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (p q : V3) (s : Bool) (u v : Num4)
    (hu : runW L l (onlyAt p ⟨1, 0, 0, 0⟩) q = u) (hv : runW L l (onlyAt p ⟨0, 0, 1, 0⟩) q = v) :
    table L l p q s = fun i j => star (![partC s u, partC s v] i) * ![partC s u, partC s v] j := by
  funext i j
  simp only [table, readRow, hu, hv]

theorem side_run_with (L : Fin 3 → V3 → ZMod 4) (p : V3) : runW L [] (onlyAt p ⟨1, 0, 0, 0⟩) p = ⟨1, 0, 0, 0⟩ := by
  simp [runW, onlyAt]

theorem side_run_against (L : Fin 3 → V3 → ZMod 4) (p : V3) :
    runW L [] (onlyAt p ⟨0, 0, 1, 0⟩) p = ⟨0, 0, 1, 0⟩ := by
  simp [runW, onlyAt]

theorem tick_behind_at_one_nought_with :
    runW tubeLinks [.tick 0] (onlyAt ⟨1, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩ = ⟨0, 0, 1, 0⟩ := by decide

theorem tick_behind_at_one_nought_against :
    runW tubeLinks [.tick 0] (onlyAt ⟨1, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩ = ⟨0, 0, 0, -1⟩ := by decide

theorem tick_behind_at_one_one_with :
    runW tubeLinks [.tick 0] (onlyAt ⟨1, 1, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 1, 0⟩ = ⟨0, 0, 1, 0⟩ := by decide

theorem tick_behind_at_one_one_against :
    runW tubeLinks [.tick 0] (onlyAt ⟨1, 1, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 1, 0⟩ = ⟨0, 0, 0, -1⟩ := by decide

theorem E2_at_one_one_with :
    runW tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨1, 1, 0⟩ ⟨1, 0, 0, 0⟩) ⟨1, 1, 0⟩ = ⟨1, -1, 0, 0⟩ := by
  decide

theorem E2_at_one_one_against :
    runW tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] (onlyAt ⟨1, 1, 0⟩ ⟨0, 0, 1, 0⟩) ⟨1, 1, 0⟩ = ⟨-1, 1, 2, 0⟩ := by
  decide

theorem behind_one_nought : behind 0 ⟨1, 0, 0⟩ = ⟨0, 0, 0⟩ := rfl

theorem behind_one_one : behind 0 ⟨1, 1, 0⟩ = ⟨0, 1, 0⟩ := rfl

/-- 4. Reading C at (1, 0, 0) and at (1, 1, 0) gives the same three tables. -/
theorem under_the_tube_form_reading_C_gives_the_same_tables_at_one_nought_and_one_one :
    table tubeLinks [] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ false = table tubeLinks [] ⟨1, 1, 0⟩ ⟨1, 1, 0⟩ false ∧
      table tubeLinks [.tick 0] ⟨1, 0, 0⟩ (behind 0 ⟨1, 0, 0⟩) false =
        table tubeLinks [.tick 0] ⟨1, 1, 0⟩ (behind 0 ⟨1, 1, 0⟩) false ∧
      table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ true =
        table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 1, 0⟩ ⟨1, 1, 0⟩ true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [a_table_of_two_runs _ _ _ _ _ _ _ (side_run_with tubeLinks _) (side_run_against tubeLinks _),
      a_table_of_two_runs _ _ _ _ _ _ _ (side_run_with tubeLinks _) (side_run_against tubeLinks _)]
  · rw [behind_one_nought, behind_one_one,
      a_table_of_two_runs _ _ _ _ _ _ _ tick_behind_at_one_nought_with tick_behind_at_one_nought_against,
      a_table_of_two_runs _ _ _ _ _ _ _ tick_behind_at_one_one_with tick_behind_at_one_one_against]
  · rw [a_table_of_two_runs _ _ _ _ _ _ _ E2_at_one_nought_with E2_at_one_nought_against,
      a_table_of_two_runs _ _ _ _ _ _ _ E2_at_one_one_with E2_at_one_one_against]
    funext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [partC, toC]

theorem against_the_axis_the_hand_of_a_table_is_the_real_part_of_its_off_corner (E : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : (E 1 1).im = 0) :
    hand !![(0 : ℂ), 0; 0, 1] !![(1 : ℂ), -Complex.I; Complex.I, 1] E = (E 0 1).re := by
  simp only [hand, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  simp [h11]

theorem the_side_table_against_the_axis (L : Fin 3 → V3 → ZMod 4) (p : V3) :
    table L [] p p false = !![(0 : ℂ), 0; 0, 1] := by
  rw [a_table_of_two_runs _ _ _ _ _ _ _ (side_run_with L p) (side_run_against L p)]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [partC, toC]

/-- 5. The hand of reading C at (1, 0, 0) is minus 2. -/
theorem under_the_tube_form_the_hand_of_reading_C_at_one_nought_is_minus_two :
    hand (table tubeLinks [] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ false) (table tubeLinks [.tick 0] ⟨1, 0, 0⟩ (behind 0 ⟨1, 0, 0⟩) false)
      (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ true) = -2 := by
  have hY : table tubeLinks [.tick 0] ⟨1, 0, 0⟩ (behind 0 ⟨1, 0, 0⟩) false =
      !![(1 : ℂ), -Complex.I; Complex.I, 1] := by
    rw [behind_one_nought,
      a_table_of_two_runs _ _ _ _ _ _ _ tick_behind_at_one_nought_with tick_behind_at_one_nought_against]
    funext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [partC, toC]
  rw [the_side_table_against_the_axis, hY,
    against_the_axis_the_hand_of_a_table_is_the_real_part_of_its_off_corner _
      (every_table_is_real_in_its_second_corner tubeLinks _ _ _ _),
    a_table_of_two_runs _ _ _ _ _ _ _ E2_at_one_nought_with E2_at_one_nought_against]
  simp [partC, toC]
  norm_num

/-! ### 4. Every place -/

/-- 4. Reading A at every place on an even row gives the origin's three tables. -/
theorem under_the_tube_form_reading_A_at_every_place_on_an_even_row_gives_the_origins_tables (p : V3)
    (hp : p.y % 2 = 0) :
    table tubeLinks [] p p true = table tubeLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true ∧
      table tubeLinks [.tick 0] p (ahead 0 p) true = table tubeLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true ∧
      table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] p p false =
        table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false := by
  refine ⟨the_side_tables_agree _ _ _, the_one_tick_tables_agree _ _ _, ?_⟩
  have e := every_place_is_a_corner_moved_by_an_even_step p
  rw [hp] at e
  rw [e, under_the_tube_form_every_table_moved_by_an_even_step_is_the_table_here _ _ _ _ moveless_E1]
  rcases Int.emod_two_eq_zero_or_one p.x with h | h
  · rw [h]
  · rw [h]
    exact under_the_tube_form_the_E1_table_at_the_origin_is_the_E1_table_at_one_nought.symm

/-- 4. Reading B at every place on an even column gives the origin's three tables. -/
theorem under_the_tube_form_reading_B_at_every_place_on_an_even_column_gives_the_origins_tables (p : V3)
    (hp : p.x % 2 = 0) :
    table tubeLinks [] p p true = table tubeLinks [] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true ∧
      table tubeLinks [.tick 0] p (ahead 0 p) true = table tubeLinks [.tick 0] ⟨0, 0, 0⟩ (ahead 0 ⟨0, 0, 0⟩) true ∧
      table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] p p false =
        table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false := by
  refine ⟨the_side_tables_agree _ _ _, the_one_tick_tables_agree _ _ _, ?_⟩
  have e := every_place_is_a_corner_moved_by_an_even_step p
  rw [hp] at e
  rw [e, under_the_tube_form_every_table_moved_by_an_even_step_is_the_table_here _ _ _ _ moveless_four_ticks]
  rcases Int.emod_two_eq_zero_or_one p.y with h | h
  · rw [h]
  · rw [h]
    exact under_the_tube_form_the_E2_table_at_the_origin_is_the_E2_table_at_nought_one.symm

/-- 4. Reading C at every place on an odd column gives the three tables at (1, 0, 0). -/
theorem under_the_tube_form_reading_C_at_every_place_on_an_odd_column_gives_the_tables_at_one_nought (p : V3)
    (hp : p.x % 2 = 1) :
    table tubeLinks [] p p false = table tubeLinks [] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ false ∧
      table tubeLinks [.tick 0] p (behind 0 p) false =
        table tubeLinks [.tick 0] ⟨1, 0, 0⟩ (behind 0 ⟨1, 0, 0⟩) false ∧
      table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] p p true =
        table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ true := by
  obtain ⟨cZ, cY, cE⟩ := under_the_tube_form_reading_C_gives_the_same_tables_at_one_nought_and_one_one
  have e := every_place_is_a_corner_moved_by_an_even_step p
  rw [hp] at e
  refine ⟨?_, ?_, ?_⟩
  · rw [e, under_the_tube_form_every_table_moved_by_an_even_step_is_the_table_here _ _ _ _ moveless_nil]
    rcases Int.emod_two_eq_zero_or_one p.y with h | h
    · rw [h]
    · rw [h]; exact cZ.symm
  · rw [e, behind_shift, under_the_tube_form_every_table_moved_by_an_even_step_is_the_table_here _ _ _ _
      moveless_one_tick]
    rcases Int.emod_two_eq_zero_or_one p.y with h | h
    · rw [h]
    · rw [h]; exact cY.symm
  · rw [e, under_the_tube_form_every_table_moved_by_an_even_step_is_the_table_here _ _ _ _ moveless_four_ticks]
    rcases Int.emod_two_eq_zero_or_one p.y with h | h
    · rw [h]
    · rw [h]; exact cE.symm

/-- 5. The hands at every place. -/
theorem under_the_tube_form_every_place_reads_the_origins_hand (p : V3) :
    (p.y % 2 = 0 → hand (table tubeLinks [] p p true) (table tubeLinks [.tick 0] p (ahead 0 p) true)
      (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] p p false) = 2) ∧
    (p.x % 2 = 0 → hand (table tubeLinks [] p p true) (table tubeLinks [.tick 0] p (ahead 0 p) true)
      (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] p p false) = -2) ∧
    (p.x % 2 = 1 → hand (table tubeLinks [] p p false) (table tubeLinks [.tick 0] p (behind 0 p) false)
      (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] p p true) = -2) := by
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨a, b, c⟩ := under_the_tube_form_reading_A_at_every_place_on_an_even_row_gives_the_origins_tables p hp
    rw [a, b, c]
    exact under_the_tube_form_the_E1_hand_is_two_at_the_origin_and_at_one_nought.1
  · obtain ⟨a, b, c⟩ := under_the_tube_form_reading_B_at_every_place_on_an_even_column_gives_the_origins_tables p hp
    rw [a, b, c]
    exact under_the_tube_form_the_three_have_hand_minus_two_at_the_origin_and_one_cell_over.1
  · obtain ⟨a, b, c⟩ :=
      under_the_tube_form_reading_C_at_every_place_on_an_odd_column_gives_the_tables_at_one_nought p hp
    rw [a, b, c]
    exact under_the_tube_form_the_hand_of_reading_C_at_one_nought_is_minus_two

/-- 5. Every place is seen by B or by C, and the origin and (1, 0, 0) are both seen by A. -/
theorem every_place_is_seen_by_B_or_C_and_A_sees_both_corners_of_the_first_row (p : V3) :
    (p.x % 2 = 0 ∨ p.x % 2 = 1) ∧ (⟨0, 0, 0⟩ : V3).y % 2 = 0 ∧ (⟨1, 0, 0⟩ : V3).y % 2 = 0 :=
  ⟨Int.emod_two_eq_zero_or_one p.x, rfl, rfl⟩

/-! ### 5. Real maps between any two places under one reading -/

theorem a_real_map_fixing_three_tables_with_a_nonzero_hand_sends_i_to_i
    (φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (L : Fin 3 → V3 → ZMod 4)
    (l1 l2 l3 : List WorldStep) (p q1 q2 q3 : V3) (s1 s2 s3 : Bool)
    (hh : hand (table L l1 p q1 s1) (table L l2 p q2 s2) (table L l3 p q3 s3) ≠ 0)
    (h1 : φ (table L l1 p q1 s1) = table L l1 p q1 s1) (h2 : φ (table L l2 p q2 s2) = table L l2 p q2 s2)
    (h3 : φ (table L l3 p q3 s3) = table L l3 p q3 s3) : φ iOne = iOne := by
  have T := fun (l : List WorldStep) (q : V3) (s : Bool) => every_table_is_its_own_adjoint L l p q s
  have R := fun (l : List WorldStep) (q : V3) (s : Bool) => every_table_is_real_in_its_second_corner L l p q s
  have e := a_real_map_carrying_three_tables_to_three_sends_i_by_the_ratio_of_their_hands φ _ _ _ _ _ _
    (T l1 q1 s1).1 (T l1 q1 s1).2 (R l1 q1 s1) (T l2 q2 s2).1 (T l2 q2 s2).2 (R l2 q2 s2)
    (T l3 q3 s3).1 (T l3 q3 s3).2 (R l3 q3 s3)
    (T l1 q1 s1).1 (T l1 q1 s1).2 (R l1 q1 s1) (T l2 q2 s2).1 (T l2 q2 s2).2 (R l2 q2 s2)
    (T l3 q3 s3).1 (T l3 q3 s3).2 (R l3 q3 s3) h1 h2 h3 rfl rfl rfl
  exact a_real_map_with_equal_nonzero_hands_sends_i_to_i φ _ hh e

/-- 6. Reading A: any two places on even rows. -/
theorem under_the_tube_form_reading_A_ties_any_two_places_on_even_rows (p q : V3) (hp : p.y % 2 = 0)
    (hq : q.y % 2 = 0) (φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hZ : φ (table tubeLinks [] p p true) = table tubeLinks [] q q true)
    (hY : φ (table tubeLinks [.tick 0] p (ahead 0 p) true) = table tubeLinks [.tick 0] q (ahead 0 q) true)
    (hE : φ (table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] p p false) =
      table tubeLinks [.tick 0, .tick 1, .tick 0, .tick 1] q q false) : φ iOne = iOne := by
  obtain ⟨a, b, c⟩ := under_the_tube_form_reading_A_at_every_place_on_an_even_row_gives_the_origins_tables p hp
  obtain ⟨a', b', c'⟩ := under_the_tube_form_reading_A_at_every_place_on_an_even_row_gives_the_origins_tables q hq
  rw [a, a'] at hZ
  rw [b, b'] at hY
  rw [c, c'] at hE
  exact a_real_map_fixing_three_tables_with_a_nonzero_hand_sends_i_to_i φ tubeLinks _ _ _ _ _ _ _ _ _ _
    (by rw [under_the_tube_form_the_E1_hand_is_two_at_the_origin_and_at_one_nought.1]; norm_num) hZ hY hE

/-- 6. Reading B: any two places on even columns. -/
theorem under_the_tube_form_reading_B_ties_any_two_places_on_even_columns (p q : V3) (hp : p.x % 2 = 0)
    (hq : q.x % 2 = 0) (φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hZ : φ (table tubeLinks [] p p true) = table tubeLinks [] q q true)
    (hY : φ (table tubeLinks [.tick 0] p (ahead 0 p) true) = table tubeLinks [.tick 0] q (ahead 0 q) true)
    (hE : φ (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] p p false) =
      table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] q q false) : φ iOne = iOne := by
  obtain ⟨a, b, c⟩ := under_the_tube_form_reading_B_at_every_place_on_an_even_column_gives_the_origins_tables p hp
  obtain ⟨a', b', c'⟩ := under_the_tube_form_reading_B_at_every_place_on_an_even_column_gives_the_origins_tables q hq
  rw [a, a'] at hZ
  rw [b, b'] at hY
  rw [c, c'] at hE
  exact a_real_map_fixing_three_tables_with_a_nonzero_hand_sends_i_to_i φ tubeLinks _ _ _ _ _ _ _ _ _ _
    (by rw [under_the_tube_form_the_three_have_hand_minus_two_at_the_origin_and_one_cell_over.1]; norm_num) hZ hY hE

/-- 6. Reading C: any two places on odd columns. -/
theorem under_the_tube_form_reading_C_ties_any_two_places_on_odd_columns (p q : V3) (hp : p.x % 2 = 1)
    (hq : q.x % 2 = 1) (φ : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hZ : φ (table tubeLinks [] p p false) = table tubeLinks [] q q false)
    (hY : φ (table tubeLinks [.tick 0] p (behind 0 p) false) = table tubeLinks [.tick 0] q (behind 0 q) false)
    (hE : φ (table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] p p true) =
      table tubeLinks [.tick 1, .tick 0, .tick 1, .tick 0] q q true) : φ iOne = iOne := by
  obtain ⟨a, b, c⟩ := under_the_tube_form_reading_C_at_every_place_on_an_odd_column_gives_the_tables_at_one_nought p hp
  obtain ⟨a', b', c'⟩ :=
    under_the_tube_form_reading_C_at_every_place_on_an_odd_column_gives_the_tables_at_one_nought q hq
  rw [a, a'] at hZ
  rw [b, b'] at hY
  rw [c, c'] at hE
  exact a_real_map_fixing_three_tables_with_a_nonzero_hand_sends_i_to_i φ tubeLinks _ _ _ _ _ _ _ _ _ _
    (by rw [under_the_tube_form_the_hand_of_reading_C_at_one_nought_is_minus_two]; norm_num) hZ hY hE

end APFOne.TheHandOfAPlace
