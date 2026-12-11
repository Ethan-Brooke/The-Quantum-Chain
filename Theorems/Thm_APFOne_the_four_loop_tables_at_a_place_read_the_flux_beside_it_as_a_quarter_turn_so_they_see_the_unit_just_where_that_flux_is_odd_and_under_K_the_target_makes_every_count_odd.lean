/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-08; not gated, not reviewed)
name: APFOne_the_four_loop_tables_at_a_place_read_the_flux_beside_it_as_a_quarter_turn_so_they_see_the_unit_just_where_that_flux_is_odd_and_under_K_the_target_makes_every_count_odd
title: Through any links, at any place, each of the four loop tables (two loop words of four ticks, read back at the place on either side) reads the flux through the two squares on one side of the place as a quarter turn: its hand against the side reading and one tick read ahead is two times the imaginary part of i to that flux, with a sign. So a place sees its unit through its four loop tables just where the flux on some side of it is odd; where one square at the place carries count c and the other three nought, just where c is odd. So under K in a plane, every place sees its unit just where every loop count is odd; and in space, under K, a loop square across the third axis whose corner sees its unit has an odd count, which with closure and every place alike gives row 500's ends
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 16:04 Pacific: "50 - hmmmm, seems like cheating - it
 needs a how, can we focus on that next?". Call 50 of the TEE_UP of 16:01. Record 135 (a), the interface-local
 target. Row 497 (tables, their hand, the two tables the same through every links, and a place moved); row 499
 (the word made unit is three times the hand times i); row 495 (K in the plane); row 496 (K in space); row 500
 (closure and every place alike in space, with one odd count); Sib's 246, section 2.
status: PROVED as stated, about the SUPPLIED world's own run of row 492 through any links. Nothing is derived from
 the inputs.
statement: in words.
 1. A count of quarter turns read as i to that count adds as counts add, and its adjoint is the reverse count.
 2. One tick through a link reads, at each place, the part with the axis from the place behind and the part
    against it from the place ahead, each turned by its link: as complex numbers, the relay's sum and difference.
 3. At the origin, through any links, each of the four loop tables' two rows is a sum of two unit complex numbers:
    i to the loop count of one square beside the origin and i to the reverse loop count of the square next to it,
    the two squares on one side of the origin.
 4. So each loop table's hand is plus or minus two times the imaginary part of i to the flux through those two
    squares: east (the squares at the origin and one step back along the second axis), west, south and north.
 5. At any place, the same, by a place moved (row 497).
 6. The imaginary part of i to a count is nought just where the count is nought or a half turn.
 7. So a place sees its unit through its four loop tables just where the flux through the two squares on some
    side of it is odd.
 8. Where one of the four squares at a place carries count c and the other three nought, the place sees its unit
    just where c is one or three.
 9. So under K in a plane (row 495's K, on the squares of that plane whose loop count is not nought), every place
    of that plane sees its unit through its four loop tables just where every loop square of that plane has count
    one or three.
 10. In space, under K in space (row 496), for a flux whose counts across the third axis are the links' loop
    counts: a loop square across the third axis whose lower corner sees its unit through its four loop tables
    has count one or three.
 11. So, with closure and every place alike in space (row 500), such a square gives row 500's ends: no tube
    across the first two axes, the tube array in every section the same at every height, and every count the
    square's count or its reverse.
note: The how of the odd count. A loop word carries a way's number round the place by two ways that meet again at
 the place; through links they come back turned against each other by i to the flux they enclose. The two sharp
 tables (the side reading and one tick) read that turn's imaginary part. A flux of one or three turns them by i or
 minus i, the unit; a flux of two turns them by minus one, a sign, which no table reads as a hand. By row 499, a
 hand not nought makes the unit from the three tables. By script, not typed: at the origin, of all 81 words of
 four ticks along the three axes, read back on either side, with one loop square across the third axis of count
 c at the origin and the others nought, only the four loop tables have a hand not nought, and only for c one or
 three. What this is not: it does not type that no other word sees more, it does not say that a place whose four
 loop tables have no hand cannot get the unit from longer words, and it reads record 135 (a)'s shortest words as
 the four loop tables. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_AQuarterTurnAsAComplexNumberTheLoopCountOfASquareInThePlaneTheTwoLoopWordsAndAPlaceSeeingItsUnitThroughItsFourLoopTables
import Theorems.Thm_APFOne_through_the_links_turned_over_every_hand_of_three_tables_is_reversed_so_under_the_checkerboard_hands_it_turns_over_one_cell_over_and_under_the_tube_form_it_does_not
import Theorems.Thm_APFOne_in_the_plane_K_and_H_hold_exactly_for_the_tube_array_one_loop_square_in_every_two_by_two_cell_so_A2_with_the_unit_and_every_place_alike_gives_the_tube_form
import Theorems.Thm_APFOne_in_space_K_closure_every_place_alike_and_one_odd_loop_square_give_the_quarter_turn_about_every_tube_so_one_tube_direction_and_the_tube_array_in_every_section
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying APFOne.SibsCarryingByComplexMultiples

namespace APFOne.TheHandOfAPlace

/-! ### 1. A count of quarter turns as a complex number -/

theorem qtC_add (a b : ZMod 4) : qtC (a + b) = qtC a * qtC b := by
  simp only [qtC]
  rw [← pow_add, ZMod.val_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

theorem I_cube : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]; ring

theorem qtC_zero : qtC 0 = 1 := rfl
theorem qtC_one : qtC 1 = Complex.I := by
  show Complex.I ^ (1 : ZMod 4).val = Complex.I
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
theorem qtC_two : qtC 2 = -1 := by
  show Complex.I ^ (2 : ZMod 4).val = -1
  rw [show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
theorem qtC_three : qtC 3 = -Complex.I := by
  show Complex.I ^ (3 : ZMod 4).val = -Complex.I
  rw [show (3 : ZMod 4).val = 3 from rfl, pow_succ, Complex.I_sq]; ring

theorem star_qtC (a : ZMod 4) : star (qtC a) = qtC (-a) := by
  rcases iPow_lit a with rfl | rfl | rfl | rfl
  · simp [qtC_zero]
  · rw [show -(1 : ZMod 4) = 3 from rfl, qtC_one, qtC_three, Complex.star_def, Complex.conj_I]
  · rw [show -(2 : ZMod 4) = 2 from rfl, qtC_two]; simp
  · rw [show -(3 : ZMod 4) = 1 from rfl, qtC_one, qtC_three]; simp [Complex.star_def, Complex.conj_I]

theorem star_qtC_mul (a : ZMod 4) : star (qtC a) * qtC a = 1 := by
  rw [star_qtC, ← qtC_add, neg_add_cancel, qtC_zero]

theorem qtC_loop (L : Fin 3 → V3 → ZMod 4) (c : V3) :
    qtC (loopXY L c) = qtC (L 0 c) * qtC (L 1 (ahead 0 c)) * qtC (-L 0 (ahead 1 c)) * qtC (-L 1 c) := by
  unfold loopXY
  rw [sub_eq_add_neg, sub_eq_add_neg, qtC_add, qtC_add, qtC_add]

theorem qtC_neg_loop (L : Fin 3 → V3 → ZMod 4) (c : V3) :
    qtC (-loopXY L c) = qtC (-L 0 c) * qtC (-L 1 (ahead 0 c)) * qtC (L 0 (ahead 1 c)) * qtC (L 1 c) := by
  have e : -loopXY L c = -L 0 c + -L 1 (ahead 0 c) + L 0 (ahead 1 c) + L 1 c := by unfold loopXY; ring
  rw [e, qtC_add, qtC_add, qtC_add]

/-! ### 1b. One tick, as complex numbers -/

theorem partC_relay_true (X : Num4) :
    partC true (APFPaper6.MarkWorld.relay X) = partC true X + Complex.I * partC false X := by
  apply Complex.ext <;> simp [partC, toC, APFPaper6.MarkWorld.relay, sub_eq_add_neg]

theorem partC_relay_false (X : Num4) :
    partC false (APFPaper6.MarkWorld.relay X) = partC true X - Complex.I * partC false X := by
  apply Complex.ext <;> simp [partC, toC, APFPaper6.MarkWorld.relay, sub_eq_add_neg]

theorem partC_false_trueFrom (a b : Num4) : partC false (trueFrom a b) = partC false b := by
  simp [partC, toC, trueFrom]

theorem tick_true (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) (q : V3) :
    partC true (tickThrough k lnk ψ q) =
      qtC (lnk (behind k q)) * (partC true (ψ (behind k q)) + Complex.I * partC false (ψ (behind k q))) := by
  simp only [tickThrough, partC_true_trueFrom, partC_iPow, partC_relay_true, qtC]

theorem tick_false (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) (q : V3) :
    partC false (tickThrough k lnk ψ q) =
      qtC (-(lnk q)) * (partC true (ψ (ahead k q)) - Complex.I * partC false (ψ (ahead k q))) := by
  simp only [tickThrough, partC_false_trueFrom, partC_iPow, partC_relay_false, qtC]

theorem partC_onlyAt (s : Bool) (p q : V3) (v : Num4) :
    partC s (onlyAt p v q) = if q = p then partC s v else 0 := by
  by_cases h : q = p
  · simp [onlyAt, h]
  · simp [onlyAt, h, partC, toC]

/-! ### 2. The four loop tables at the origin -/

theorem loopA_false_rows (L : Fin 3 → V3 → ZMod 4) :
    partC false (runW L loopA (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩) =
        Complex.I * qtC (loopXY L ⟨0, -1, 0⟩) - Complex.I * qtC (-loopXY L ⟨0, 0, 0⟩) ∧
      partC false (runW L loopA (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩) =
        qtC (loopXY L ⟨0, -1, 0⟩) + qtC (-loopXY L ⟨0, 0, 0⟩) := by
  rw [qtC_loop, qtC_neg_loop]
  constructor
  · show partC false (tickThrough 0 (L 0) (tickThrough 1 (L 1) (tickThrough 0 (L 0) (tickThrough 1 (L 1)
      (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩)))) ⟨0, 0, 0⟩) = _
    simp only [tick_true, tick_false, partC_onlyAt, behind, ahead]
    simp [partC, toC]
    ring_nf
    try simp only [Complex.I_sq]
    try simp only [I_cube]
    try ring_nf
  · show partC false (tickThrough 0 (L 0) (tickThrough 1 (L 1) (tickThrough 0 (L 0) (tickThrough 1 (L 1)
      (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩)))) ⟨0, 0, 0⟩) = _
    simp only [tick_true, tick_false, partC_onlyAt, behind, ahead]
    simp [partC, toC]
    ring_nf
    try simp only [Complex.I_sq]
    try simp only [I_cube]
    try ring_nf


theorem loopA_true_rows (L : Fin 3 → V3 → ZMod 4) :
    partC true (runW L loopA (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩) =
        qtC (-loopXY L ⟨-1, -1, 0⟩) + qtC (loopXY L ⟨-1, 0, 0⟩) ∧
      partC true (runW L loopA (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩) =
        Complex.I * qtC (loopXY L ⟨-1, 0, 0⟩) - Complex.I * qtC (-loopXY L ⟨-1, -1, 0⟩) := by
  rw [qtC_loop, qtC_neg_loop]
  constructor
  · show partC true (tickThrough 0 (L 0) (tickThrough 1 (L 1) (tickThrough 0 (L 0) (tickThrough 1 (L 1)
      (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩)))) ⟨0, 0, 0⟩) = _
    simp only [tick_true, tick_false, partC_onlyAt, behind, ahead]
    simp [partC, toC]
    ring_nf
    try simp only [Complex.I_sq]
    try simp only [I_cube]
    try ring_nf
  · show partC true (tickThrough 0 (L 0) (tickThrough 1 (L 1) (tickThrough 0 (L 0) (tickThrough 1 (L 1)
      (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩)))) ⟨0, 0, 0⟩) = _
    simp only [tick_true, tick_false, partC_onlyAt, behind, ahead]
    simp [partC, toC]
    ring_nf
    try simp only [Complex.I_sq]
    try simp only [I_cube]
    try ring_nf

theorem loopB_true_rows (L : Fin 3 → V3 → ZMod 4) :
    partC true (runW L loopB (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩) =
        qtC (loopXY L ⟨-1, -1, 0⟩) + qtC (-loopXY L ⟨0, -1, 0⟩) ∧
      partC true (runW L loopB (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩) =
        Complex.I * qtC (-loopXY L ⟨0, -1, 0⟩) - Complex.I * qtC (loopXY L ⟨-1, -1, 0⟩) := by
  rw [qtC_loop, qtC_neg_loop]
  constructor
  · show partC true (tickThrough 1 (L 1) (tickThrough 0 (L 0) (tickThrough 1 (L 1) (tickThrough 0 (L 0)
      (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩)))) ⟨0, 0, 0⟩) = _
    simp only [tick_true, tick_false, partC_onlyAt, behind, ahead]
    simp [partC, toC]
    ring_nf
    try simp only [Complex.I_sq]
    try simp only [I_cube]
    try ring_nf
  · show partC true (tickThrough 1 (L 1) (tickThrough 0 (L 0) (tickThrough 1 (L 1) (tickThrough 0 (L 0)
      (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩)))) ⟨0, 0, 0⟩) = _
    simp only [tick_true, tick_false, partC_onlyAt, behind, ahead]
    simp [partC, toC]
    ring_nf
    try simp only [Complex.I_sq]
    try simp only [I_cube]
    try ring_nf

theorem loopB_false_rows (L : Fin 3 → V3 → ZMod 4) :
    partC false (runW L loopB (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) ⟨0, 0, 0⟩) =
        Complex.I * qtC (-loopXY L ⟨-1, 0, 0⟩) - Complex.I * qtC (loopXY L ⟨0, 0, 0⟩) ∧
      partC false (runW L loopB (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) ⟨0, 0, 0⟩) =
        qtC (-loopXY L ⟨-1, 0, 0⟩) + qtC (loopXY L ⟨0, 0, 0⟩) := by
  rw [qtC_loop, qtC_neg_loop]
  constructor
  · show partC false (tickThrough 1 (L 1) (tickThrough 0 (L 0) (tickThrough 1 (L 1) (tickThrough 0 (L 0)
      (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩)))) ⟨0, 0, 0⟩) = _
    simp only [tick_true, tick_false, partC_onlyAt, behind, ahead]
    simp [partC, toC]
    ring_nf
    try simp only [Complex.I_sq]
    try simp only [I_cube]
    try ring_nf
  · show partC false (tickThrough 1 (L 1) (tickThrough 0 (L 0) (tickThrough 1 (L 1) (tickThrough 0 (L 0)
      (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩)))) ⟨0, 0, 0⟩) = _
    simp only [tick_true, tick_false, partC_onlyAt, behind, ahead]
    simp [partC, toC]
    ring_nf
    try simp only [Complex.I_sq]
    try simp only [I_cube]
    try ring_nf

/-! ### 3. Two rows and the real part of their off corner -/

theorem re_of_the_rows_against (X Y : ℂ) :
    (star (Complex.I * X - Complex.I * Y) * (X + Y)).re = -2 * (X * star Y).im := by
  simp only [Complex.star_def, map_sub, map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

theorem re_of_the_rows_with (X Y : ℂ) :
    (star (X + Y) * (Complex.I * Y - Complex.I * X)).re = 2 * (X * star Y).im := by
  simp only [Complex.star_def, map_add, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im]
  ring

theorem qtC_mul_star (a b : ZMod 4) : qtC a * star (qtC b) = qtC (a - b) := by
  rw [star_qtC, ← qtC_add, sub_eq_add_neg]

theorem the_off_corner (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (p q : V3) (s : Bool) :
    table L l p q s 0 1 =
      star (partC s (runW L l (onlyAt p ⟨1, 0, 0, 0⟩) q)) * partC s (runW L l (onlyAt p ⟨0, 0, 1, 0⟩) q) := rfl

/-! ### 4. The four loop tables at the origin: the real part of the off corner -/

theorem east_at_the_origin (L : Fin 3 → V3 → ZMod 4) :
    (table L loopA ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false 0 1).re =
      -2 * (qtC (loopXY L ⟨0, 0, 0⟩ + loopXY L ⟨0, -1, 0⟩)).im := by
  obtain ⟨r0, r1⟩ := loopA_false_rows L
  rw [the_off_corner, r0, r1, re_of_the_rows_against, qtC_mul_star]
  congr 3; ring

theorem west_at_the_origin (L : Fin 3 → V3 → ZMod 4) :
    (table L loopA ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true 0 1).re =
      -2 * (qtC (loopXY L ⟨-1, 0, 0⟩ + loopXY L ⟨-1, -1, 0⟩)).im := by
  obtain ⟨r0, r1⟩ := loopA_true_rows L
  rw [the_off_corner, r0, r1, re_of_the_rows_with, qtC_mul_star]
  have e : -loopXY L ⟨-1, -1, 0⟩ - loopXY L ⟨-1, 0, 0⟩ = -(loopXY L ⟨-1, 0, 0⟩ + loopXY L ⟨-1, -1, 0⟩) := by ring
  rw [e, ← star_qtC]
  simp [Complex.star_def]

theorem south_at_the_origin (L : Fin 3 → V3 → ZMod 4) :
    (table L loopB ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ true 0 1).re =
      2 * (qtC (loopXY L ⟨0, -1, 0⟩ + loopXY L ⟨-1, -1, 0⟩)).im := by
  obtain ⟨r0, r1⟩ := loopB_true_rows L
  rw [the_off_corner, r0, r1, re_of_the_rows_with, qtC_mul_star]
  congr 3; ring

theorem north_at_the_origin (L : Fin 3 → V3 → ZMod 4) :
    (table L loopB ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ false 0 1).re =
      2 * (qtC (loopXY L ⟨0, 0, 0⟩ + loopXY L ⟨-1, 0, 0⟩)).im := by
  obtain ⟨r0, r1⟩ := loopB_false_rows L
  rw [the_off_corner, r0, r1, re_of_the_rows_against, qtC_mul_star]
  have e : -loopXY L ⟨-1, 0, 0⟩ - loopXY L ⟨0, 0, 0⟩ = -(loopXY L ⟨0, 0, 0⟩ + loopXY L ⟨-1, 0, 0⟩) := by ring
  rw [e, ← star_qtC]
  simp [Complex.star_def]

/-! ### 5. At every place, by a place moved -/

theorem moveless_loopA : Moveless loopA := moveless_ticks [1, 0, 1, 0]
theorem moveless_loopB : Moveless loopB := moveless_ticks [0, 1, 0, 1]

theorem the_origin_moved (p : V3) : shiftV ⟨0, 0, 0⟩ p = p := by
  apply V3.ext <;> simp [shiftV]

theorem loopXY_pullL (L : Fin 3 → V3 → ZMod 4) (a c : V3) : loopXY (pullL a L) c = loopXY L (shiftV c a) := by
  simp only [loopXY, pullL, ahead_shift]

theorem back_one_moved (p : V3) : shiftV ⟨0, -1, 0⟩ p = behind 1 p := by
  apply V3.ext
  all_goals simp only [shiftV, behind]
  all_goals ring

theorem back_zero_moved (p : V3) : shiftV ⟨-1, 0, 0⟩ p = behind 0 p := by
  apply V3.ext
  all_goals simp only [shiftV, behind]
  all_goals ring

theorem back_both_moved (p : V3) : shiftV ⟨-1, -1, 0⟩ p = behind 1 (behind 0 p) := by
  apply V3.ext
  all_goals simp only [shiftV, behind]
  all_goals ring

theorem the_table_at_a_place (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (hl : Moveless l) (p : V3) (s : Bool) :
    table L l p p s = table (pullL p L) l ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ s := by
  have h := a_place_moved_reads_what_the_links_read_from_moved_places_read L l hl p ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ s
  rwa [the_origin_moved] at h

theorem the_hand_at_a_place (L : Fin 3 → V3 → ZMod 4) (l : List WorldStep) (p : V3) (s : Bool) :
    hand (table L [] p p true) (table L [.tick 0] p (ahead 0 p) true) (table L l p p s) =
      (table L l p p s 0 1).re := by
  obtain ⟨h10, h00⟩ := every_table_is_its_own_adjoint L l p p s
  exact against_the_two_the_hand_of_a_table_is_the_real_part_of_its_off_corner L p _ h10 h00

theorem the_east_loop_table_reads_the_flux_east_of_the_place (L : Fin 3 → V3 → ZMod 4) (p : V3) :
    hand (table L [] p p true) (table L [.tick 0] p (ahead 0 p) true) (table L loopA p p false) =
      -2 * (qtC (eastFlux L p)).im := by
  rw [the_hand_at_a_place, the_table_at_a_place L loopA moveless_loopA, east_at_the_origin, loopXY_pullL,
    loopXY_pullL, the_origin_moved, back_one_moved]
  rfl

theorem the_west_loop_table_reads_the_flux_west_of_the_place (L : Fin 3 → V3 → ZMod 4) (p : V3) :
    hand (table L [] p p true) (table L [.tick 0] p (ahead 0 p) true) (table L loopA p p true) =
      -2 * (qtC (westFlux L p)).im := by
  rw [the_hand_at_a_place, the_table_at_a_place L loopA moveless_loopA, west_at_the_origin, loopXY_pullL,
    loopXY_pullL, back_zero_moved, back_both_moved]
  rfl

theorem the_south_loop_table_reads_the_flux_south_of_the_place (L : Fin 3 → V3 → ZMod 4) (p : V3) :
    hand (table L [] p p true) (table L [.tick 0] p (ahead 0 p) true) (table L loopB p p true) =
      2 * (qtC (southFlux L p)).im := by
  rw [the_hand_at_a_place, the_table_at_a_place L loopB moveless_loopB, south_at_the_origin, loopXY_pullL,
    loopXY_pullL, back_one_moved, back_both_moved]
  rfl

theorem the_north_loop_table_reads_the_flux_north_of_the_place (L : Fin 3 → V3 → ZMod 4) (p : V3) :
    hand (table L [] p p true) (table L [.tick 0] p (ahead 0 p) true) (table L loopB p p false) =
      2 * (qtC (northFlux L p)).im := by
  rw [the_hand_at_a_place, the_table_at_a_place L loopB moveless_loopB, north_at_the_origin, loopXY_pullL,
    loopXY_pullL, the_origin_moved, back_zero_moved]
  rfl

/-! ### 6. The imaginary part of a quarter turn -/

theorem im_qtC_ne_zero (m : ZMod 4) : (qtC m).im ≠ 0 ↔ m = 1 ∨ m = 3 := by
  rcases iPow_lit m with rfl | rfl | rfl | rfl
  · rw [qtC_zero]; simp only [Complex.one_im, ne_eq, not_true_eq_false, false_iff]; decide
  · rw [qtC_one]; simp
  · rw [qtC_two]; simp only [Complex.neg_im, Complex.one_im, neg_zero, ne_eq, not_true_eq_false, false_iff]; decide
  · rw [qtC_three]; simp

theorem two_times_ne_zero (r : ℝ) (m : ZMod 4) (h : r ≠ 0) : r * (qtC m).im ≠ 0 ↔ m = 1 ∨ m = 3 := by
  rw [← im_qtC_ne_zero]
  constructor
  · intro hm h0; exact hm (by rw [h0, mul_zero])
  · intro hm; exact mul_ne_zero h hm

/-! ### 7. A place sees its unit just where some flux beside it is odd -/

theorem a_place_sees_its_unit_through_its_four_loop_tables_just_where_the_flux_on_some_side_of_it_is_odd
    (L : Fin 3 → V3 → ZMod 4) (p : V3) :
    seesTheUnit L p ↔ (eastFlux L p = 1 ∨ eastFlux L p = 3) ∨ (westFlux L p = 1 ∨ westFlux L p = 3) ∨
      (southFlux L p = 1 ∨ southFlux L p = 3) ∨ (northFlux L p = 1 ∨ northFlux L p = 3) := by
  unfold seesTheUnit
  rw [the_east_loop_table_reads_the_flux_east_of_the_place, the_west_loop_table_reads_the_flux_west_of_the_place,
    the_south_loop_table_reads_the_flux_south_of_the_place, the_north_loop_table_reads_the_flux_north_of_the_place,
    two_times_ne_zero _ _ (by norm_num), two_times_ne_zero _ _ (by norm_num), two_times_ne_zero _ _ (by norm_num),
    two_times_ne_zero _ _ (by norm_num)]

/-! ### 8. One square at a place: seen just where its count is odd -/

theorem where_one_square_at_a_place_carries_c_and_the_others_nought_the_place_sees_its_unit_just_where_c_is_odd
    (L : Fin 3 → V3 → ZMod 4) (p : V3) (c : ZMod 4)
    (h : (loopXY L p = c ∧ loopXY L (behind 0 p) = 0 ∧ loopXY L (behind 1 p) = 0 ∧
            loopXY L (behind 1 (behind 0 p)) = 0) ∨
          (loopXY L p = 0 ∧ loopXY L (behind 0 p) = c ∧ loopXY L (behind 1 p) = 0 ∧
            loopXY L (behind 1 (behind 0 p)) = 0) ∨
          (loopXY L p = 0 ∧ loopXY L (behind 0 p) = 0 ∧ loopXY L (behind 1 p) = c ∧
            loopXY L (behind 1 (behind 0 p)) = 0) ∨
          (loopXY L p = 0 ∧ loopXY L (behind 0 p) = 0 ∧ loopXY L (behind 1 p) = 0 ∧
            loopXY L (behind 1 (behind 0 p)) = c)) :
    seesTheUnit L p ↔ c = 1 ∨ c = 3 := by
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  have h03 : (0 : ZMod 4) ≠ 3 := by decide
  rw [a_place_sees_its_unit_through_its_four_loop_tables_just_where_the_flux_on_some_side_of_it_is_odd]
  unfold eastFlux westFlux southFlux northFlux
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    rw [h1, h2, h3, h4] <;> simp only [add_zero, zero_add, h01, h03, false_or, or_false] <;> tauto

/-! ### 9. Under K in a plane -/

theorem nought_beside (L : Fin 3 → V3 → ZMod 4) (z : ℤ)
    (hK : APFOne.TilingUnderH.K {s : ℤ × ℤ | loopXY L ⟨s.1, s.2, z⟩ ≠ 0}) {v s t : ℤ × ℤ}
    (hs : loopXY L ⟨s.1, s.2, z⟩ ≠ 0) (hcs : APFOne.TilingUnderH.corner v s)
    (hct : APFOne.TilingUnderH.corner v t) (hts : t ≠ s) : loopXY L ⟨t.1, t.2, z⟩ = 0 := by
  by_contra ht
  exact hts (APFOne.TilingUnderH.one_square _ hK ht hs hct hcs)

theorem under_K_in_a_plane_every_place_there_sees_its_unit_through_its_four_loop_tables_just_where_every_loop_square_there_has_an_odd_count
    (L : Fin 3 → V3 → ZMod 4) (z : ℤ)
    (hK : APFOne.TilingUnderH.K {s : ℤ × ℤ | loopXY L ⟨s.1, s.2, z⟩ ≠ 0}) :
    (∀ v : ℤ × ℤ, seesTheUnit L ⟨v.1, v.2, z⟩) ↔
      ∀ s : ℤ × ℤ, loopXY L ⟨s.1, s.2, z⟩ ≠ 0 → loopXY L ⟨s.1, s.2, z⟩ = 1 ∨ loopXY L ⟨s.1, s.2, z⟩ = 3 := by
  constructor
  · intro hsee s hs
    have c1 : APFOne.TilingUnderH.corner s s := ⟨Or.inl (by ring), Or.inl (by ring)⟩
    have z1 := nought_beside L z hK hs c1 (t := (s.1 - 1, s.2)) ⟨Or.inr (by simp), Or.inl (by simp)⟩
      (by intro e; have := congrArg Prod.fst e; dsimp only at this; omega)
    have z2 := nought_beside L z hK hs c1 (t := (s.1, s.2 - 1)) ⟨Or.inl (by simp), Or.inr (by simp)⟩
      (by intro e; have := congrArg Prod.snd e; dsimp only at this; omega)
    have z3 := nought_beside L z hK hs c1 (t := (s.1 - 1, s.2 - 1)) ⟨Or.inr (by simp), Or.inr (by simp)⟩
      (by intro e; have := congrArg Prod.fst e; dsimp only at this; omega)
    exact (where_one_square_at_a_place_carries_c_and_the_others_nought_the_place_sees_its_unit_just_where_c_is_odd
      L ⟨s.1, s.2, z⟩ _ (Or.inl ⟨rfl, z1, z2, z3⟩)).mp (hsee s)
  · intro hodd v
    obtain ⟨s, ⟨hs, hc⟩, -⟩ := hK v
    have hs' : loopXY L ⟨s.1, s.2, z⟩ ≠ 0 := hs
    obtain ⟨hx | hx, hy | hy⟩ := hc
    · have e : s = v := Prod.ext (by linarith) (by linarith)
      subst e
      have c1 : APFOne.TilingUnderH.corner s s := ⟨Or.inl (by ring), Or.inl (by ring)⟩
      have z1 := nought_beside L z hK hs' c1 (t := (s.1 - 1, s.2)) ⟨Or.inr (by simp), Or.inl (by simp)⟩
        (by intro e; have := congrArg Prod.fst e; dsimp only at this; omega)
      have z2 := nought_beside L z hK hs' c1 (t := (s.1, s.2 - 1)) ⟨Or.inl (by simp), Or.inr (by simp)⟩
        (by intro e; have := congrArg Prod.snd e; dsimp only at this; omega)
      have z3 := nought_beside L z hK hs' c1 (t := (s.1 - 1, s.2 - 1)) ⟨Or.inr (by simp), Or.inr (by simp)⟩
        (by intro e; have := congrArg Prod.fst e; dsimp only at this; omega)
      exact (where_one_square_at_a_place_carries_c_and_the_others_nought_the_place_sees_its_unit_just_where_c_is_odd
        L ⟨s.1, s.2, z⟩ _ (Or.inl ⟨rfl, z1, z2, z3⟩)).mpr (hodd s hs')
    · have e : s = (v.1, v.2 - 1) := Prod.ext (by simp; linarith) (by simp; linarith)
      subst e
      have cv : APFOne.TilingUnderH.corner v (v.1, v.2 - 1) := ⟨Or.inl (by simp), Or.inr (by simp)⟩
      have z1 := nought_beside L z hK hs' cv (t := (v.1, v.2)) ⟨Or.inl (by simp), Or.inl (by simp)⟩
        (by intro e; have := congrArg Prod.snd e; dsimp only at this; omega)
      have z2 := nought_beside L z hK hs' cv (t := (v.1 - 1, v.2)) ⟨Or.inr (by simp), Or.inl (by simp)⟩
        (by intro e; have := congrArg Prod.fst e; dsimp only at this; omega)
      have z3 := nought_beside L z hK hs' cv (t := (v.1 - 1, v.2 - 1)) ⟨Or.inr (by simp), Or.inr (by simp)⟩
        (by intro e; have := congrArg Prod.fst e; dsimp only at this; omega)
      exact (where_one_square_at_a_place_carries_c_and_the_others_nought_the_place_sees_its_unit_just_where_c_is_odd
        L ⟨v.1, v.2, z⟩ _ (Or.inr (Or.inr (Or.inl ⟨z1, z2, rfl, z3⟩)))).mpr (hodd _ hs')
    · have e : s = (v.1 - 1, v.2) := Prod.ext (by simp; linarith) (by simp; linarith)
      subst e
      have cv : APFOne.TilingUnderH.corner v (v.1 - 1, v.2) := ⟨Or.inr (by simp), Or.inl (by simp)⟩
      have z1 := nought_beside L z hK hs' cv (t := (v.1, v.2)) ⟨Or.inl (by simp), Or.inl (by simp)⟩
        (by intro e; have := congrArg Prod.fst e; dsimp only at this; omega)
      have z2 := nought_beside L z hK hs' cv (t := (v.1, v.2 - 1)) ⟨Or.inl (by simp), Or.inr (by simp)⟩
        (by intro e; have := congrArg Prod.fst e; dsimp only at this; omega)
      have z3 := nought_beside L z hK hs' cv (t := (v.1 - 1, v.2 - 1)) ⟨Or.inr (by simp), Or.inr (by simp)⟩
        (by intro e; have := congrArg Prod.snd e; dsimp only at this; omega)
      exact (where_one_square_at_a_place_carries_c_and_the_others_nought_the_place_sees_its_unit_just_where_c_is_odd
        L ⟨v.1, v.2, z⟩ _ (Or.inr (Or.inl ⟨z1, rfl, z2, z3⟩))).mpr (hodd _ hs')
    · have e : s = (v.1 - 1, v.2 - 1) := Prod.ext (by simp; linarith) (by simp; linarith)
      subst e
      have cv : APFOne.TilingUnderH.corner v (v.1 - 1, v.2 - 1) := ⟨Or.inr (by simp), Or.inr (by simp)⟩
      have z1 := nought_beside L z hK hs' cv (t := (v.1, v.2)) ⟨Or.inl (by simp), Or.inl (by simp)⟩
        (by intro e; have := congrArg Prod.fst e; dsimp only at this; omega)
      have z2 := nought_beside L z hK hs' cv (t := (v.1 - 1, v.2)) ⟨Or.inr (by simp), Or.inl (by simp)⟩
        (by intro e; have := congrArg Prod.snd e; dsimp only at this; omega)
      have z3 := nought_beside L z hK hs' cv (t := (v.1, v.2 - 1)) ⟨Or.inl (by simp), Or.inr (by simp)⟩
        (by intro e; have := congrArg Prod.fst e; dsimp only at this; omega)
      exact (where_one_square_at_a_place_carries_c_and_the_others_nought_the_place_sees_its_unit_just_where_c_is_odd
        L ⟨v.1, v.2, z⟩ _ (Or.inr (Or.inr (Or.inr ⟨z1, z2, z3, rfl⟩)))).mpr (hodd _ hs')

/-! ### 10. In space -/

theorem in_space_under_K_a_loop_square_across_the_third_axis_whose_corner_sees_its_unit_has_an_odd_count
    (L : Fin 3 → V3 → ZMod 4) (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4)
    (hf : ∀ c : ℤ × ℤ × ℤ, f 2 c = loopXY L ⟨c.1, c.2.1, c.2.2⟩) (hK : APFOne.TubesInSpace.K3 f)
    (x y z : ℤ) (hs : f 2 (x, y, z) ≠ 0) (hsee : seesTheUnit L ⟨x, y, z⟩) :
    f 2 (x, y, z) = 1 ∨ f 2 (x, y, z) = 3 := by
  obtain ⟨u, -, hu⟩ := hK (x, y, z)
  have hc0 : APFOne.TubesInSpace.corner3 (x, y, z) 2 (x, y, z) := ⟨rfl, Or.inl (by ring), Or.inl (by ring)⟩
  have e0 := hu (2, (x, y, z)) ⟨hs, hc0⟩
  have zero_at : ∀ c : ℤ × ℤ × ℤ, APFOne.TubesInSpace.corner3 (x, y, z) 2 c → c ≠ (x, y, z) → f 2 c = 0 := by
    intro c hc hne
    by_contra h
    have e1 := hu (2, c) ⟨h, hc⟩
    exact hne (congrArg Prod.snd (e1.trans e0.symm))
  have z1 := zero_at (x - 1, y, z) ⟨rfl, Or.inr (by ring), Or.inl (by ring)⟩
    (by intro e; have := congrArg Prod.fst e; dsimp only at this; omega)
  have z2 := zero_at (x, y - 1, z) ⟨rfl, Or.inl (by ring), Or.inr (by ring)⟩
    (by intro e; have := congrArg (fun q => q.2.1) e; dsimp only at this; omega)
  have z3 := zero_at (x - 1, y - 1, z) ⟨rfl, Or.inr (by ring), Or.inr (by ring)⟩
    (by intro e; have := congrArg Prod.fst e; dsimp only at this; omega)
  rw [hf] at hs z1 z2 z3 ⊢
  exact (where_one_square_at_a_place_carries_c_and_the_others_nought_the_place_sees_its_unit_just_where_c_is_odd
    L ⟨x, y, z⟩ _ (Or.inl ⟨rfl, z1, z2, z3⟩)).mp hsee

theorem in_space_K_closure_every_place_alike_and_a_loop_square_across_the_third_axis_whose_corner_sees_its_unit_give_the_tube_array_in_every_section
    (L : Fin 3 → V3 → ZMod 4) (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4)
    (hf : ∀ c : ℤ × ℤ × ℤ, f 2 c = loopXY L ⟨c.1, c.2.1, c.2.2⟩) (hK : APFOne.TubesInSpace.K3 f)
    (hC : APFOne.TubesInSpace.closure f) (hH : APFOne.TubesInSpace.H3 f)
    (x y z : ℤ) (hs : f 2 (x, y, z) ≠ 0) (hsee : seesTheUnit L ⟨x, y, z⟩) :
    (∀ c, f 0 c = 0 ∧ f 1 c = 0) ∧
      (∃ s0, ∀ z', APFOne.TubesInSpace.section3 f z' = APFOne.TilingUnderH.tubeArray s0) ∧
      (∀ n c, f n c ≠ 0 → f n c = f 2 (x, y, z) ∨ f n c = -f 2 (x, y, z)) ∧
      (f 2 (x, y, z) = 1 ∨ f 2 (x, y, z) = 3) := by
  have hodd := in_space_under_K_a_loop_square_across_the_third_axis_whose_corner_sees_its_unit_has_an_odd_count
    L f hf hK x y z hs hsee
  exact ⟨(APFOne.TubesInSpace.K_closure_every_place_alike_and_one_odd_count_give_the_tube_array_in_every_section
      f hK hC hH x y z hodd).1,
    (APFOne.TubesInSpace.K_closure_every_place_alike_and_one_odd_count_give_the_tube_array_in_every_section
      f hK hC hH x y z hodd).2.1,
    (APFOne.TubesInSpace.K_closure_every_place_alike_and_one_odd_count_give_the_tube_array_in_every_section
      f hK hC hH x y z hodd).2.2, hodd⟩

end APFOne.TheHandOfAPlace
