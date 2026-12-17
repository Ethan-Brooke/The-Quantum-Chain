/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-15, pass 762; research, record 196)
name: APFOne_the_round_is_the_published_right_handed_Weyl_walk_under_a_quarter_turn_of_the_second_part_with_axes_read_cyclically_and_the_left_handed_one_with_one_axis_reflected
title: The round is the published right-handed Weyl walk under a quarter turn of the second part, with axes read
 cyclically, and the left-handed one with one axis reflected
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-15 20:33 Pacific: "Agree ... Good, proceed", to this seat's order of 20:31,
 item 1: the verified map asked for by SEO's note as the Seeker relays it (Seeker 205C: "distinguish a matching
 dispersion from a verified map between the two walks") and by Seeker 205B ("which known walk corresponds to the
 APF rule"). Found by script at 20:31 (40 random momenta) and here typed. Used: pass 760's round as a matrix (row
 1655) and the published walks of the companion definition node.
status: PROVED, matrices on complex parts, at every complex momentum; research rows under record 196. No claim
 beyond the statement.
statement: (1) The quarter turn of the second part is unitary. (2) **The round, after a quarter turn of its second
 part, is the published right-handed Weyl walk after the same quarter turn, with the published axes x, y, z read
 as the round's second, third and first:** frameQ · roundM κ = dpPlus (κ2, κ3, κ1) · frameQ, at every complex
 momentum. (3) So the round is the published right-handed walk conjugated by the quarter turn. (4) **With the
 published second axis reflected, the same round is the published left-handed walk:** frameQ · roundM κ = dpMinus
 (κ2, −κ3, κ1) · frameQ. (5) So the two published walks are one walk with one axis reflected: dpPlus (a, b, c) =
 dpMinus (a, −b, c).
note: What it means. Not only a matching dispersion: the round's symbol is the published walk's symbol, entry by
 entry, under one fixed frame, a quarter turn of the second part, the same quarter turn as pass 444's Stokes
 module. The relabelling x, y, z → second, third, first is cyclic, so it keeps the orientation of the axes: the
 round is the right-handed walk. The left-handed reading needs one axis reflected (4, 5), so which hand the round
 is depends on the orientation of the axes alone, as record 200's orientation and Sib's part 9 (the hand is a
 frame) have it. Scale: the published ci are cos of ki over the square root of three in their Cartesian
 coordinates; here they are cos of the round's own per-axis momenta, one step per axis per round. WHAT IT DOES NOT
 SHOW. The eight corner coefficients typed one by one (they follow from (2) by the uniqueness of a trigonometric
 polynomial's coefficients, by hand); the six-step cycle of the November ledger (row 61 there), a separate object
 not compared here; the coupling and the mass of pass 760; links; makings; any weight read as a probability. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No
 claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_ThePauliMatricesThePublishedWeylWalksOfBothHandsOnTheBodyCentredCubicLatticeAndAQuarterTurnOfTheSecondPart
set_option autoImplicit false

namespace APFOne.WeylMatch

open APFOne.DiracWalk Matrix

/-- 1. The quarter turn of the second part is unitary. -/
theorem the_quarter_turn_of_the_second_part_is_unitary : frameQ * frameQᴴ = 1 ∧ frameQᴴ * frameQ = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [frameQ, Matrix.mul_apply, Fin.sum_univ_two]

/-- 2. **The round, after a quarter turn of its second part, is the published right-handed Weyl walk after the same
quarter turn, with the published axes x, y, z read as the round's second, third and first.** -/
theorem the_round_is_the_published_right_handed_walk_under_a_quarter_turn_with_axes_read_cyclically
    (κ : ℂ × ℂ × ℂ) : frameQ * roundM κ = dpPlus (κ.2.1, κ.2.2, κ.1) * frameQ := by
  have i3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  have i4 : Complex.I ^ 4 = 1 := by rw [pow_succ, i3, neg_mul, Complex.I_mul_I, neg_neg]
  have i5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, i4, one_mul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [frameQ, roundM, stepM, gX, gY, gZ, dpPlus, pX, pY, pZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [Complex.I_sq, i3, i4, i5] <;> ring

/-- 3. So the round is the published right-handed walk conjugated by the quarter turn. -/
theorem the_round_is_the_published_right_handed_walk_conjugated_by_the_quarter_turn (κ : ℂ × ℂ × ℂ) :
    roundM κ = frameQᴴ * dpPlus (κ.2.1, κ.2.2, κ.1) * frameQ := by
  rw [Matrix.mul_assoc, ← the_round_is_the_published_right_handed_walk_under_a_quarter_turn_with_axes_read_cyclically,
    ← Matrix.mul_assoc, the_quarter_turn_of_the_second_part_is_unitary.2, Matrix.one_mul]

/-- 4. **With the published second axis reflected, the same round is the published left-handed walk.** -/
theorem with_one_axis_reflected_the_round_is_the_published_left_handed_walk (κ : ℂ × ℂ × ℂ) :
    frameQ * roundM κ = dpMinus (κ.2.1, -κ.2.2, κ.1) * frameQ := by
  have i3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  have i4 : Complex.I ^ 4 = 1 := by rw [pow_succ, i3, neg_mul, Complex.I_mul_I, neg_neg]
  have i5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, i4, one_mul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [frameQ, roundM, stepM, gX, gY, gZ, dpMinus, pX, pY, pZ, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.cos_neg, Complex.sin_neg] <;>
    ring_nf <;> simp only [Complex.I_sq, i3, i4, i5] <;> ring

/-- 5. **So the two published walks are one walk with one axis reflected.** -/
theorem the_two_published_walks_are_one_walk_with_one_axis_reflected (a b c : ℂ) :
    dpPlus (a, b, c) = dpMinus (a, -b, c) := by
  have h2 := the_round_is_the_published_right_handed_walk_under_a_quarter_turn_with_axes_read_cyclically (c, a, b)
  have h4 := with_one_axis_reflected_the_round_is_the_published_left_handed_walk (c, a, b)
  have h : dpPlus (a, b, c) * frameQ = dpMinus (a, -b, c) * frameQ := h2.symm.trans h4
  have hu := the_quarter_turn_of_the_second_part_is_unitary.1
  calc dpPlus (a, b, c) = dpPlus (a, b, c) * frameQ * frameQᴴ := by rw [Matrix.mul_assoc, hu, Matrix.mul_one]
    _ = dpMinus (a, -b, c) * frameQ * frameQᴴ := by rw [h]
    _ = dpMinus (a, -b, c) := by rw [Matrix.mul_assoc, hu, Matrix.mul_one]

end APFOne.WeylMatch
