/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-08; not gated, not reviewed)
name: APFOne_in_space_K_closure_every_place_alike_and_one_odd_loop_square_give_the_quarter_turn_about_every_tube_so_one_tube_direction_and_the_tube_array_in_every_section
title: In space, under K, closure and every place alike, with one loop square across the third axis of odd count: the turn and move taking one corner of that square to the next is the quarter turn about its axis; every loop square's count is that count or its reverse; so every tube runs along the third axis and every section is the tube array, the same at every height; and the counts are one hand for the world or the checkerboard. The tube form meets every hypothesis
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 15:17 Pacific: "Proceed as asvised". NOTE pass 461,
 section 1: the two symmetry steps, (a) H gives the quarter turn about each tube's axis, (b) H in space gives the
 section's positions. Record 135 (b). Rows 495 and 496. The proof of the tube array from K and the quarter turns
 retypes the end of row 495's K_and_H_give_the_tube_array, with the quarter turns given in place of H in the plane.
 The CORRECTION of 13:14: every place alike leaves one hand for the world, or the checkerboard.
status: PROVED as stated, about SUPPLIED fluxes on the squares of the grid. Nothing is derived from the inputs.
statement: in words.
 1. A turn and move takes the corners of a square to the corners of the square the tables name (one lemma for each
    of the twenty-four turns, then for any), and every sign is one or minus one.
 2. A turn and move that keeps the flux takes a loop square to a loop square.
 3. If a turn and move takes the lower corner of a square across the third axis to the next corner along the first
    axis, and keeps that square's normal and lower corner, it is the quarter turn about the third axis (turn 10) or
    the half turn about the second (turn 2).
 4. Under K and every place alike, if a loop square across the third axis has an odd count, the turn and move from
    its lower corner to the next corner keeps the square; the half turn would reverse the count, so it is the
    quarter turn about the square's axis, and that quarter turn keeps every loop square (row 496's turnKeeps).
 5. Under K and every place alike, every loop square's count is that square's count or its reverse.
 6. The tube array follows from K in the plane and the quarter turn about every loop square.
 7. So, under K, closure and every place alike, with one loop square across the third axis of odd count: no loop
    square has its normal along the first or second axis; every section is the tube array, the same at every
    height; and every count is the one count or its reverse.
 8. The tube form meets K, closure and every place alike, with count one at the origin's square; the quarter
    turns about the third axis with moves of the right parity carry any place to any other. So the hypotheses of
    7 are met.
 9. Under K and every place alike, the quarter turn about every loop square across the third axis of odd count
    keeps every count across that axis. Two such turns, about neighbouring tubes, make a move of two steps along
    a diagonal, so the counts repeat on every diagonal step of two.
 10. So the count of every tube is the count of the tube at the array's corner where its cell has that cell's
    colour in the checkerboard of cells, and the count of the next tube where it has the other colour; and these
    two counts are equal or reverse. Every place alike leaves one hand for the world, or the checkerboard.
note: What this is not. It does not choose between one hand for the world and the checkerboard: statement 10
 narrows every place alike to those two (the CORRECTION of 13:14 found them by script); rows 497 and 499 bear on
 the choice. The odd count
 is a hypothesis here: where every loop count is nought or a half turn the bridge's effects do not generate the
 unit (Sib's file of 3 December, beside the tree). The third axis is the naming of the tube's axis. No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheTwentyFourProperTurnsOfTheGridOnPlacesAndOnSquaresAFluxKeptByATurnAndMoveAndEveryPlaceAlikeInSpace
import Theorems.Thm_APFOne_in_space_K_and_closure_make_straight_tubes_a_quarter_turn_about_one_keeps_every_tube_one_way_and_with_H_in_the_section_the_tubes_are_the_tube_form
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFOne.TubesInSpace

variable (f : Fin 3 → ℤ × ℤ × ℤ → ZMod 4)

/-! ### 1. The turns on squares -/

theorem corner_image_0 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 0 t v) (axisImg 0 n) (imgLower 0 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_1 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 1 t v) (axisImg 1 n) (imgLower 1 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_2 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 2 t v) (axisImg 2 n) (imgLower 2 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_3 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 3 t v) (axisImg 3 n) (imgLower 3 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_4 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 4 t v) (axisImg 4 n) (imgLower 4 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_5 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 5 t v) (axisImg 5 n) (imgLower 5 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_6 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 6 t v) (axisImg 6 n) (imgLower 6 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_7 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 7 t v) (axisImg 7 n) (imgLower 7 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_8 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 8 t v) (axisImg 8 n) (imgLower 8 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_9 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 9 t v) (axisImg 9 n) (imgLower 9 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_10 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 10 t v) (axisImg 10 n) (imgLower 10 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_11 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 11 t v) (axisImg 11 n) (imgLower 11 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_12 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 12 t v) (axisImg 12 n) (imgLower 12 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_13 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 13 t v) (axisImg 13 n) (imgLower 13 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_14 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 14 t v) (axisImg 14 n) (imgLower 14 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_15 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 15 t v) (axisImg 15 n) (imgLower 15 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_16 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 16 t v) (axisImg 16 n) (imgLower 16 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_17 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 17 t v) (axisImg 17 n) (imgLower 17 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_18 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 18 t v) (axisImg 18 n) (imgLower 18 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_19 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 19 t v) (axisImg 19 n) (imgLower 19 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_20 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 20 t v) (axisImg 20 n) (imgLower 20 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_21 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 21 t v) (axisImg 21 n) (imgLower 21 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_22 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 22 t v) (axisImg 22 n) (imgLower 22 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image_23 (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act 23 t v) (axisImg 23 n) (imgLower 23 t n c) := by
  obtain ⟨v1, v2, v3⟩ := v
  obtain ⟨c1, c2, c3⟩ := c
  obtain ⟨t1, t2, t3⟩ := t
  fin_cases n <;> simp [corner3, act, imgLower, rot, axisImg, shiftImg, vadd3] at h ⊢ <;> omega

theorem corner_image (r : Fin 24) (t v : ℤ × ℤ × ℤ) (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : corner3 v n c) :
    corner3 (act r t v) (axisImg r n) (imgLower r t n c) := by
  obtain ⟨k, hk⟩ := r
  interval_cases k
  · exact corner_image_0 t v n c h
  · exact corner_image_1 t v n c h
  · exact corner_image_2 t v n c h
  · exact corner_image_3 t v n c h
  · exact corner_image_4 t v n c h
  · exact corner_image_5 t v n c h
  · exact corner_image_6 t v n c h
  · exact corner_image_7 t v n c h
  · exact corner_image_8 t v n c h
  · exact corner_image_9 t v n c h
  · exact corner_image_10 t v n c h
  · exact corner_image_11 t v n c h
  · exact corner_image_12 t v n c h
  · exact corner_image_13 t v n c h
  · exact corner_image_14 t v n c h
  · exact corner_image_15 t v n c h
  · exact corner_image_16 t v n c h
  · exact corner_image_17 t v n c h
  · exact corner_image_18 t v n c h
  · exact corner_image_19 t v n c h
  · exact corner_image_20 t v n c h
  · exact corner_image_21 t v n c h
  · exact corner_image_22 t v n c h
  · exact corner_image_23 t v n c h

theorem sgn_pm (r : Fin 24) (n : Fin 3) : sgnImg r n = 1 ∨ sgnImg r n = -1 := by
  obtain ⟨k, hk⟩ := r
  interval_cases k <;> fin_cases n <;> simp [sgnImg]

theorem pm_mul_ne (s : ℤ) (hs : s = 1 ∨ s = -1) (x : ZMod 4) (hx : x ≠ 0) : (s : ZMod 4) * x ≠ 0 := by
  rcases hs with rfl | rfl
  · simpa using hx
  · simpa using hx

theorem a_kept_flux_takes_a_loop_square_to_a_loop_square (r : Fin 24) (t : ℤ × ℤ × ℤ) (hk : keeps3 f r t)
    (n : Fin 3) (c : ℤ × ℤ × ℤ) (h : f n c ≠ 0) : f (axisImg r n) (imgLower r t n c) ≠ 0 := by
  rw [hk n c]
  exact pm_mul_ne _ (sgn_pm r n) _ h

theorem corner_self (n : Fin 3) (c : ℤ × ℤ × ℤ) : corner3 c n c := by
  obtain ⟨c1, c2, c3⟩ := c
  fin_cases n <;> simp [corner3]

/-! ### 2. From one corner to the next -/

theorem only_two (r : Fin 24) (t : ℤ × ℤ × ℤ) (x y z : ℤ) (hp : act r t (x, y, z) = (x + 1, y, z))
    (hax : axisImg r 2 = 2) (hlow : imgLower r t 2 (x, y, z) = (x, y, z)) : r = 10 ∨ r = 2 := by
  obtain ⟨t1, t2, t3⟩ := t
  obtain ⟨k, hk⟩ := r
  interval_cases k <;> simp [act, imgLower, rot, axisImg, shiftImg, vadd3] at hp hax hlow ⊢ <;> omega

theorem from_one_corner_to_the_next_is_the_quarter_turn_about_the_squares_axis (hK : K3 f) (hH : H3 f)
    (x y z : ℤ) (hodd : f 2 (x, y, z) = 1 ∨ f 2 (x, y, z) = 3) : turnKeeps x y f := by
  obtain ⟨r, t, hk, hp⟩ := hH (x, y, z) (x + 1, y, z)
  have hs : f 2 (x, y, z) ≠ 0 := by rcases hodd with h | h <;> rw [h] <;> decide
  have himg := a_kept_flux_takes_a_loop_square_to_a_loop_square f r t hk 2 (x, y, z) hs
  have hc1 : corner3 (x + 1, y, z) 2 (x, y, z) := by simp [corner3]
  have hc2 := corner_image r t (x, y, z) 2 (x, y, z) (corner_self 2 (x, y, z))
  rw [hp] at hc2
  obtain ⟨hax, hlow⟩ := one_square3 f hK himg hs hc2 hc1
  rcases only_two r t x y z hp hax hlow with rfl | rfl
  · obtain ⟨t1, t2, t3⟩ := t
    simp [act, rot, vadd3] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    intro n c hnc
    have h := a_kept_flux_takes_a_loop_square_to_a_loop_square f 10 (t1, t2, t3) hk n c hnc
    have e1 : axisImg 10 n = turnN n := by fin_cases n <;> rfl
    have e2 : imgLower 10 (t1, t2, t3) n c = turnC x y n c := by
      obtain ⟨c1, c2, c3⟩ := c
      fin_cases n <;> simp [imgLower, rot, shiftImg, vadd3, turnC] <;> omega
    rw [← e1, ← e2]
    exact h
  · exfalso
    have e := hk 2 (x, y, z)
    rw [hax, hlow] at e
    have hsg : sgnImg 2 2 = -1 := rfl
    rw [hsg] at e
    rcases hodd with h | h <;> rw [h] at e <;> revert e <;> decide

/-! ### 3. Every count is the one count or its reverse -/

theorem every_count_is_the_one_or_its_reverse (hK : K3 f) (hH : H3 f) (x y z : ℤ) (hs : f 2 (x, y, z) ≠ 0)
    (n : Fin 3) (c : ℤ × ℤ × ℤ) (hnc : f n c ≠ 0) : f n c = f 2 (x, y, z) ∨ f n c = -f 2 (x, y, z) := by
  obtain ⟨r, t, hk, hp⟩ := hH (x, y, z) c
  have himg := a_kept_flux_takes_a_loop_square_to_a_loop_square f r t hk 2 (x, y, z) hs
  have hc2 := corner_image r t (x, y, z) 2 (x, y, z) (corner_self 2 (x, y, z))
  rw [hp] at hc2
  obtain ⟨hax, hlow⟩ := one_square3 f hK himg hnc hc2 (corner_self n c)
  have e := hk 2 (x, y, z)
  rw [hax, hlow] at e
  rcases sgn_pm r 2 with h | h <;> rw [h] at e
  · left; simpa using e
  · right; simpa using e

theorem odd_of_odd (a b : ZMod 4) (ha : a = 1 ∨ a = 3) (h : b = a ∨ b = -a) : b = 1 ∨ b = 3 := by
  rcases ha with rfl | rfl <;> rcases h with rfl | rfl <;> decide

/-! ### 4. The tube array from K and the quarter turns, retyped from row 495 -/

theorem K_and_the_quarter_turns_give_the_tube_array (S : Set (ℤ × ℤ)) (hK : APFOne.TilingUnderH.K S)
    (hR : ∀ s ∈ S, ∀ s' ∈ S, APFOne.TilingUnderH.rotSq s s' ∈ S) :
    ∃ s0 : ℤ × ℤ, S = APFOne.TilingUnderH.tubeArray s0 := by
  obtain ⟨⟨a, b⟩, ⟨hs0, -⟩, -⟩ := hK (0, 0)
  refine ⟨(a, b), Set.ext fun s => ?_⟩
  obtain ⟨p, q⟩ := s
  simp only [APFOne.TilingUnderH.tubeArray, Set.mem_ofPred_eq]
  constructor
  · intro hs
    have hc : (a + 2 * ((p - a) / 2), b + 2 * ((q - b) / 2)) ∈ S :=
      APFOne.TilingUnderH.every_even_move S hK hR a b hs0 _ _
    have e := APFOne.TilingUnderH.one_square S hK (v := (p, q)) hs hc
      (by simp only [APFOne.TilingUnderH.corner]; omega) (by simp only [APFOne.TilingUnderH.corner]; omega)
    simp only [Prod.mk.injEq] at e
    omega
  · rintro ⟨h1, h2⟩
    have := APFOne.TilingUnderH.every_even_move S hK hR a b hs0 ((p - a) / 2) ((q - b) / 2)
    convert this using 2 <;> omega

/-! ### 5. The tube form from K, closure, every place alike and one odd count -/

theorem K_closure_every_place_alike_and_one_odd_count_give_the_tube_array_in_every_section (hK : K3 f)
    (hC : closure f) (hH : H3 f) (x y z : ℤ) (hodd : f 2 (x, y, z) = 1 ∨ f 2 (x, y, z) = 3) :
    (∀ c, f 0 c = 0 ∧ f 1 c = 0) ∧ (∃ s0, ∀ z', section3 f z' = APFOne.TilingUnderH.tubeArray s0) ∧
      (∀ n c, f n c ≠ 0 → f n c = f 2 (x, y, z) ∨ f n c = -f 2 (x, y, z)) := by
  have hs : f 2 (x, y, z) ≠ 0 := by rcases hodd with h | h <;> rw [h] <;> decide
  have hall := every_count_is_the_one_or_its_reverse f hK hH x y z hs
  have hT := from_one_corner_to_the_next_is_the_quarter_turn_about_the_squares_axis f hK hH x y z hodd
  have hx := no_tube_across f hK hC x y hT
  have hR : ∀ s ∈ section3 f 0, ∀ s' ∈ section3 f 0, APFOne.TilingUnderH.rotSq s s' ∈ section3 f 0 := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab'
    have hab0 : f 2 (a, b, 0) ≠ 0 := hab
    have hodd' := odd_of_odd _ _ hodd (hall 2 (a, b, 0) hab0)
    have hT' := from_one_corner_to_the_next_is_the_quarter_turn_about_the_squares_axis f hK hH a b 0 hodd'
    exact hT' 2 (a', b', 0) hab'
  obtain ⟨s0, hs0⟩ := K_and_the_quarter_turns_give_the_tube_array _ (the_section_meets_K f hK hx 0) hR
  refine ⟨hx, ⟨s0, fun z' => ?_⟩, hall⟩
  rw [the_section_is_the_same_at_every_height f hK hC z', hs0]

/-! ### 6. The tube form meets every hypothesis -/

theorem the_tube_form_meets_K3 : K3 tubeFlux := by
  rintro ⟨x, y, z⟩
  refine ⟨(2, (x - x % 2, y - y % 2, z)), ⟨?_, ?_⟩, ?_⟩
  · show (if (2 : Fin 3) = 2 ∧ (x - x % 2) % 2 = 0 ∧ (y - y % 2) % 2 = 0 then (1 : ZMod 4) else 0) ≠ 0
    rw [if_pos ⟨rfl, by omega, by omega⟩]
    decide
  · dsimp only [corner3]; omega
  · rintro ⟨n, c1, c2, c3⟩ ⟨hnz, hc⟩
    by_cases h : n = 2 ∧ c1 % 2 = 0 ∧ c2 % 2 = 0
    · obtain ⟨rfl, h1, h2⟩ := h
      dsimp only [corner3] at hc
      simp only [Prod.mk.injEq]
      exact ⟨by trivial, by omega, by omega, by omega⟩
    · exfalso
      apply hnz
      show (if n = 2 ∧ c1 % 2 = 0 ∧ c2 % 2 = 0 then (1 : ZMod 4) else 0) = 0
      rw [if_neg h]

theorem the_tube_form_meets_closure : closure tubeFlux := by
  rintro ⟨x, y, z⟩
  simp [tubeFlux, up]

theorem tube_keeps_0 (t : ℤ × ℤ × ℤ) (h1 : t.1 % 2 = 0) (h2 : t.2.1 % 2 = 0) : keeps3 tubeFlux 0 t := by
  obtain ⟨t1, t2, t3⟩ := t
  dsimp only at h1 h2
  rintro n ⟨c1, c2, c3⟩
  fin_cases n
  all_goals simp [tubeFlux, axisImg, sgnImg, imgLower, rot, shiftImg, vadd3]
  all_goals split_ifs
  all_goals first | rfl | (exfalso; omega)

theorem tube_keeps_10 (t : ℤ × ℤ × ℤ) (h1 : t.1 % 2 = 1) (h2 : t.2.1 % 2 = 0) : keeps3 tubeFlux 10 t := by
  obtain ⟨t1, t2, t3⟩ := t
  dsimp only at h1 h2
  rintro n ⟨c1, c2, c3⟩
  fin_cases n
  all_goals simp [tubeFlux, axisImg, sgnImg, imgLower, rot, shiftImg, vadd3]
  all_goals split_ifs
  all_goals first | rfl | (exfalso; omega)

theorem tube_keeps_1 (t : ℤ × ℤ × ℤ) (h1 : t.1 % 2 = 1) (h2 : t.2.1 % 2 = 1) : keeps3 tubeFlux 1 t := by
  obtain ⟨t1, t2, t3⟩ := t
  dsimp only at h1 h2
  rintro n ⟨c1, c2, c3⟩
  fin_cases n
  all_goals simp [tubeFlux, axisImg, sgnImg, imgLower, rot, shiftImg, vadd3]
  all_goals split_ifs
  all_goals first | rfl | (exfalso; omega)

theorem tube_keeps_9 (t : ℤ × ℤ × ℤ) (h1 : t.1 % 2 = 0) (h2 : t.2.1 % 2 = 1) : keeps3 tubeFlux 9 t := by
  obtain ⟨t1, t2, t3⟩ := t
  dsimp only at h1 h2
  rintro n ⟨c1, c2, c3⟩
  fin_cases n
  all_goals simp [tubeFlux, axisImg, sgnImg, imgLower, rot, shiftImg, vadd3]
  all_goals split_ifs
  all_goals first | rfl | (exfalso; omega)

theorem the_tube_form_meets_H3 : H3 tubeFlux := by
  rintro ⟨px, py, pz⟩ ⟨qx, qy, qz⟩
  have hp : ((qx - px) % 2 = 0 ∧ (qy - py) % 2 = 0) ∨ ((qx + px) % 2 = 1 ∧ (qy + py) % 2 = 1) ∨
      ((qx + py) % 2 = 1 ∧ (qy - px) % 2 = 0) ∨ ((qx - py) % 2 = 0 ∧ (qy + px) % 2 = 1) := by omega
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨0, (qx - px, qy - py, qz - pz), tube_keeps_0 _ h1 h2, by simp [act, rot, vadd3]⟩
  · exact ⟨1, (qx + px, qy + py, qz - pz), tube_keeps_1 _ h1 h2, by simp [act, rot, vadd3]⟩
  · exact ⟨10, (qx + py, qy - px, qz - pz), tube_keeps_10 _ h1 h2, by simp [act, rot, vadd3]⟩
  · exact ⟨9, (qx - py, qy + px, qz - pz), tube_keeps_9 _ h1 h2, by simp [act, rot, vadd3]⟩

theorem the_tube_form_has_count_one_at_the_origin : tubeFlux 2 (0, 0, 0) = 1 := by
  simp [tubeFlux]

/-! ### 7. The counts: one hand for the world or the checkerboard -/

theorem the_quarter_turn_about_an_odd_loop_square_keeps_every_count_across_the_third_axis (hK : K3 f) (hH : H3 f)
    (x y z : ℤ) (hodd : f 2 (x, y, z) = 1 ∨ f 2 (x, y, z) = 3) (c : ℤ × ℤ × ℤ) :
    f 2 (turnC x y 2 c) = f 2 c := by
  obtain ⟨r, t, hk, hp⟩ := hH (x, y, z) (x + 1, y, z)
  have hs : f 2 (x, y, z) ≠ 0 := by rcases hodd with h | h <;> rw [h] <;> decide
  have himg := a_kept_flux_takes_a_loop_square_to_a_loop_square f r t hk 2 (x, y, z) hs
  have hc1 : corner3 (x + 1, y, z) 2 (x, y, z) := by simp [corner3]
  have hc2 := corner_image r t (x, y, z) 2 (x, y, z) (corner_self 2 (x, y, z))
  rw [hp] at hc2
  obtain ⟨hax, hlow⟩ := one_square3 f hK himg hs hc2 hc1
  rcases only_two r t x y z hp hax hlow with rfl | rfl
  · obtain ⟨t1, t2, t3⟩ := t
    simp [act, rot, vadd3] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    have e := hk 2 c
    have e2 : imgLower 10 (t1, t2, t3) 2 c = turnC x y 2 c := by
      obtain ⟨c1, c2, c3⟩ := c
      simp [imgLower, rot, shiftImg, vadd3, turnC]; omega
    have hsg : sgnImg 10 2 = 1 := rfl
    have hax10 : axisImg 10 2 = 2 := rfl
    rw [e2, hsg, hax10] at e
    simpa using e
  · exfalso
    have e := hk 2 (x, y, z)
    rw [hax, hlow] at e
    have hsg : sgnImg 2 2 = -1 := rfl
    rw [hsg] at e
    rcases hodd with h | h <;> rw [h] at e <;> revert e <;> decide

theorem two_quarter_turns_give_a_move (a b a' b' : ℤ) (h : ∀ c, f 2 (turnC a b 2 c) = f 2 c)
    (h' : ∀ c, f 2 (turnC a' b' 2 c) = f 2 c) (d : ℤ × ℤ × ℤ) :
    f 2 (d.1 + (a' - a) + (b' - b), d.2.1 + (b' - b) - (a' - a), d.2.2) = f 2 d := by
  obtain ⟨dx, dy, dz⟩ := d
  have e1 := h (dy - b + a, a + b - dx, dz)
  have e2 := h' (dy - b + a, a + b - dx, dz)
  simp only [turnC] at e1 e2
  have q1 : (a + b - (a + b - dx), b - a + (dy - b + a), dz) = (dx, dy, dz) := by
    simp only [Prod.mk.injEq, and_true]; omega
  have q2 : (a' + b' - (a + b - dx), b' - a' + (dy - b + a), dz) =
      (dx + (a' - a) + (b' - b), dy + (b' - b) - (a' - a), dz) := by
    simp only [Prod.mk.injEq, and_true]; omega
  rw [q1] at e1
  rw [q2] at e2
  simp only
  rw [e2, e1]

theorem the_counts_repeat_on_the_diagonal_steps (hK : K3 f) (hC : closure f) (hH : H3 f) (x y z : ℤ)
    (hodd : f 2 (x, y, z) = 1 ∨ f 2 (x, y, z) = 3) :
    ∃ s0 : ℤ × ℤ, section3 f 0 = APFOne.TilingUnderH.tubeArray s0 ∧
      (∀ d : ℤ × ℤ × ℤ, f 2 (d.1 + 2, d.2.1 + 2, d.2.2) = f 2 d) ∧
      (∀ d : ℤ × ℤ × ℤ, f 2 (d.1 + 2, d.2.1 - 2, d.2.2) = f 2 d) := by
  obtain ⟨-, ⟨s0, hs0'⟩, hall⟩ :=
    K_closure_every_place_alike_and_one_odd_count_give_the_tube_array_in_every_section f hK hC hH x y z hodd
  have hs0 := hs0' 0
  have mem : ∀ i j : ℤ, f 2 (s0.1 + 2 * i, s0.2 + 2 * j, 0) ≠ 0 := by
    intro i j
    have h : (s0.1 + 2 * i, s0.2 + 2 * j) ∈ section3 f 0 := by
      rw [hs0]; simp only [APFOne.TilingUnderH.tubeArray, Set.mem_ofPred_eq]; omega
    exact h
  have keep : ∀ i j : ℤ, ∀ c, f 2 (turnC (s0.1 + 2 * i) (s0.2 + 2 * j) 2 c) = f 2 c := by
    intro i j
    have hodd' := odd_of_odd _ _ hodd (hall 2 _ (mem i j))
    exact the_quarter_turn_about_an_odd_loop_square_keeps_every_count_across_the_third_axis f hK hH _ _ 0 hodd'
  refine ⟨s0, hs0, ?_, ?_⟩
  · intro d
    have e := two_quarter_turns_give_a_move f (s0.1 + 2 * 0) (s0.2 + 2 * 0) (s0.1 + 2 * 0) (s0.2 + 2 * 1) (keep 0 0) (keep 0 1) d
    have q : (d.1 + (s0.1 + 2 * 0 - (s0.1 + 2 * 0)) + (s0.2 + 2 * 1 - (s0.2 + 2 * 0)),
        d.2.1 + (s0.2 + 2 * 1 - (s0.2 + 2 * 0)) - (s0.1 + 2 * 0 - (s0.1 + 2 * 0)), d.2.2) =
        (d.1 + 2, d.2.1 + 2, d.2.2) := by
      simp only [Prod.mk.injEq, and_true]; omega
    rw [q] at e
    exact e
  · intro d
    have e := two_quarter_turns_give_a_move f (s0.1 + 2 * 0) (s0.2 + 2 * 0) (s0.1 + 2 * 1) (s0.2 + 2 * 0) (keep 0 0) (keep 1 0) d
    have q : (d.1 + (s0.1 + 2 * 1 - (s0.1 + 2 * 0)) + (s0.2 + 2 * 0 - (s0.2 + 2 * 0)),
        d.2.1 + (s0.2 + 2 * 0 - (s0.2 + 2 * 0)) - (s0.1 + 2 * 1 - (s0.1 + 2 * 0)), d.2.2) =
        (d.1 + 2, d.2.1 - 2, d.2.2) := by
      simp only [Prod.mk.injEq, and_true]; omega
    rw [q] at e
    exact e

theorem diagonal_moves (T1 : ∀ d : ℤ × ℤ × ℤ, f 2 (d.1 + 2, d.2.1 + 2, d.2.2) = f 2 d)
    (T2 : ∀ d : ℤ × ℤ × ℤ, f 2 (d.1 + 2, d.2.1 - 2, d.2.2) = f 2 d) (m n : ℤ) :
    ∀ x y z : ℤ, f 2 (x + 2 * m + 2 * n, y + 2 * m - 2 * n, z) = f 2 (x, y, z) := by
  have A : ∀ m : ℤ, ∀ x y z : ℤ, f 2 (x + 2 * m, y + 2 * m, z) = f 2 (x, y, z) := by
    intro m
    induction m using Int.induction_on with
    | zero => intro x y z; simp
    | succ k ih =>
      intro x y z
      have h := T1 (x + 2 * k, y + 2 * k, z)
      simp only at h
      rw [show x + 2 * (k + 1) = x + 2 * k + 2 by ring, show y + 2 * (k + 1) = y + 2 * k + 2 by ring, h, ih]
    | pred k ih =>
      intro x y z
      have h := T1 (x + 2 * (-k - 1), y + 2 * (-k - 1), z)
      simp only at h
      rw [show x + 2 * (-k - 1) + 2 = x + 2 * -k by ring, show y + 2 * (-k - 1) + 2 = y + 2 * -k by ring,
        ih] at h
      exact h.symm
  have B : ∀ n : ℤ, ∀ x y z : ℤ, f 2 (x + 2 * n, y - 2 * n, z) = f 2 (x, y, z) := by
    intro n
    induction n using Int.induction_on with
    | zero => intro x y z; simp
    | succ k ih =>
      intro x y z
      have h := T2 (x + 2 * k, y - 2 * k, z)
      simp only at h
      rw [show x + 2 * (k + 1) = x + 2 * k + 2 by ring, show y - 2 * (k + 1) = y - 2 * k - 2 by ring, h, ih]
    | pred k ih =>
      intro x y z
      have h := T2 (x + 2 * (-k - 1), y - 2 * (-k - 1), z)
      simp only at h
      rw [show x + 2 * (-k - 1) + 2 = x + 2 * -k by ring, show y - 2 * (-k - 1) - 2 = y - 2 * -k by ring,
        ih] at h
      exact h.symm
  intro x y z
  rw [show y + 2 * m - 2 * n = (y + 2 * m) - 2 * n by ring, B n (x + 2 * m) (y + 2 * m) z, A m x y z]

theorem one_hand_for_the_world_or_the_checkerboard (hK : K3 f) (hC : closure f) (hH : H3 f) (x y z : ℤ)
    (hodd : f 2 (x, y, z) = 1 ∨ f 2 (x, y, z) = 3) :
    ∃ s0 : ℤ × ℤ, section3 f 0 = APFOne.TilingUnderH.tubeArray s0 ∧
      (∀ a b z' : ℤ, f 2 (s0.1 + 2 * a, s0.2 + 2 * b, z') =
        if (a + b) % 2 = 0 then f 2 (s0.1, s0.2, 0) else f 2 (s0.1 + 2, s0.2, 0)) ∧
      (f 2 (s0.1 + 2, s0.2, 0) = f 2 (s0.1, s0.2, 0) ∨ f 2 (s0.1 + 2, s0.2, 0) = -f 2 (s0.1, s0.2, 0)) := by
  obtain ⟨s0, hs0, T1, T2⟩ := the_counts_repeat_on_the_diagonal_steps f hK hC hH x y z hodd
  obtain ⟨-, -, hall⟩ :=
    K_closure_every_place_alike_and_one_odd_count_give_the_tube_array_in_every_section f hK hC hH x y z hodd
  have hs : f 2 (x, y, z) ≠ 0 := by rcases hodd with h | h <;> rw [h] <;> decide
  have mem : ∀ i j : ℤ, f 2 (s0.1 + 2 * i, s0.2 + 2 * j, 0) ≠ 0 := by
    intro i j
    have h : (s0.1 + 2 * i, s0.2 + 2 * j) ∈ section3 f 0 := by
      rw [hs0]; simp only [APFOne.TilingUnderH.tubeArray, Set.mem_ofPred_eq]; omega
    exact h
  have zinv : ∀ p q z' : ℤ, f 2 (p, q, 0) ≠ 0 → f 2 (p, q, z') = f 2 (p, q, 0) := by
    intro p q z' h
    exact along2 f hK hC p q 0 h z'
  refine ⟨s0, hs0, ?_, ?_⟩
  · intro a b z'
    split_ifs with hab
    · have e := diagonal_moves f T1 T2 ((a + b) / 2) ((a - b) / 2) s0.1 s0.2 z'
      have q : (s0.1 + 2 * ((a + b) / 2) + 2 * ((a - b) / 2), s0.2 + 2 * ((a + b) / 2) - 2 * ((a - b) / 2), z') =
          (s0.1 + 2 * a, s0.2 + 2 * b, z') := by
        simp only [Prod.mk.injEq, and_true]; omega
      rw [q] at e
      rw [e]
      have h0 := mem 0 0
      rw [show s0.1 + 2 * 0 = s0.1 by ring, show s0.2 + 2 * 0 = s0.2 by ring] at h0
      exact zinv _ _ z' h0
    · have e := diagonal_moves f T1 T2 ((a - 1 + b) / 2) ((a - 1 - b) / 2) (s0.1 + 2) s0.2 z'
      have q : (s0.1 + 2 + 2 * ((a - 1 + b) / 2) + 2 * ((a - 1 - b) / 2),
          s0.2 + 2 * ((a - 1 + b) / 2) - 2 * ((a - 1 - b) / 2), z') = (s0.1 + 2 * a, s0.2 + 2 * b, z') := by
        simp only [Prod.mk.injEq, and_true]; omega
      rw [q] at e
      rw [e]
      have h1 := mem 1 0
      rw [show s0.1 + 2 * 1 = s0.1 + 2 by ring, show s0.2 + 2 * 0 = s0.2 by ring] at h1
      exact zinv _ _ z' h1
  · have h0 := mem 0 0
    have h1 := mem 1 0
    rw [show s0.1 + 2 * 0 = s0.1 by ring, show s0.2 + 2 * 0 = s0.2 by ring] at h0
    rw [show s0.1 + 2 * 1 = s0.1 + 2 by ring, show s0.2 + 2 * 0 = s0.2 by ring] at h1
    have a0 := hall 2 _ h0
    have a1 := hall 2 _ h1
    rcases hodd with h | h <;> rw [h] at a0 a1 <;>
      rcases a0 with e0 | e0 <;> rcases a1 with e1 | e1 <;> rw [e0, e1] <;> decide

end APFOne.TubesInSpace
