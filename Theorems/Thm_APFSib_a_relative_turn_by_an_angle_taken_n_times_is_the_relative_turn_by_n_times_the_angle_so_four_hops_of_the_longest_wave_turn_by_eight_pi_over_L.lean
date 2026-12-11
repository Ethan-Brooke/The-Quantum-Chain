/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-26; not gated, not reviewed)
name: APFSib_a_relative_turn_by_an_angle_taken_n_times_is_the_relative_turn_by_n_times_the_angle_so_four_hops_of_the_longest_wave_turn_by_eight_pi_over_L
title: A relative turn by an angle, taken n times, is the relative turn by n times the angle; so the unit turn of one hop of the longest wave on a ring of L places, taken four times, is the turn by eight pi over L
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26 21:11 Pacific, "Proceed as advised", call 6 of
 TEE_UP_the_open_rulings_twelve_calls_for_the_author_…_2026-11-26: type the trigonometric identity that the
 builder's pass 222 leaves (a unit turn taken four times is the turn by four times the angle).
status: Ordinary trigonometry on the K layer's relativeTurn and commonTurn. No declared input is used.
statement: in words.
 1. Two relative turns by angles a and b, one after the other, are the relative turn by a + b; the same for
    common turns.
 2. A relative turn by theta taken n times is the relative turn by n theta; the same for common turns.
 3. In complex form: (cos theta + i sin theta) to the n is cos (n theta) + i sin (n theta).
 4. So on a ring of L places, where one hop of the longest wave turns by 2 pi / L, four hops turn component
    B against component A by 8 pi / L: the step that Sib's continuity file takes.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFPaper5_K3_TwoComponents
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option autoImplicit false

namespace APFSib.OurCarrier

open APFPaper5.K3 Real

/-- 1. Two relative turns compose by adding their angles. -/
theorem two_relative_turns_add_their_angles (a b : ℝ) (h : Held2) :
    relativeTurn (cos a) (sin a) (relativeTurn (cos b) (sin b) h) =
      relativeTurn (cos (a + b)) (sin (a + b)) h := by
  simp only [relativeTurn, cos_add, sin_add]
  ext <;> simp only <;> ring

/-- 1, for common turns. -/
theorem two_common_turns_add_their_angles (a b : ℝ) (h : Held2) :
    commonTurn (cos a) (sin a) (commonTurn (cos b) (sin b) h) =
      commonTurn (cos (a + b)) (sin (a + b)) h := by
  simp only [commonTurn, cos_add, sin_add]
  ext <;> simp only <;> ring

/-- 2. A relative turn by `theta` taken `n` times is the relative turn by `n theta`. -/
theorem a_relative_turn_taken_n_times (theta : ℝ) (n : ℕ) (h : Held2) :
    (relativeTurn (cos theta) (sin theta))^[n] h = relativeTurn (cos (n * theta)) (sin (n * theta)) h := by
  induction n with
  | zero =>
      simp only [Function.iterate_zero, id, Nat.cast_zero, zero_mul, cos_zero, sin_zero]
      cases h; simp [relativeTurn]
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, two_relative_turns_add_their_angles]
      push_cast; ring_nf

/-- 2, for common turns. -/
theorem a_common_turn_taken_n_times (theta : ℝ) (n : ℕ) (h : Held2) :
    (commonTurn (cos theta) (sin theta))^[n] h = commonTurn (cos (n * theta)) (sin (n * theta)) h := by
  induction n with
  | zero =>
      simp only [Function.iterate_zero, id, Nat.cast_zero, zero_mul, cos_zero, sin_zero]
      cases h; simp [commonTurn]
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, two_common_turns_add_their_angles]
      push_cast; ring_nf

/-- 3. De Moivre, in the complex form. -/
theorem de_moivre (theta : ℝ) (n : ℕ) :
    ((Real.cos theta : ℂ) + (Real.sin theta : ℂ) * Complex.I) ^ n =
      (Real.cos (n * theta) : ℂ) + (Real.sin (n * theta) : ℂ) * Complex.I := by
  have h := Complex.cos_add_sin_mul_I_pow n (theta : ℂ)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  rw [h, Complex.ofReal_cos, Complex.ofReal_sin]
  push_cast
  ring

/-- 4. Four hops of the longest wave on a ring of `L` places turn B against A by `8 pi / L`. -/
theorem four_hops_of_the_longest_wave_turn_by_eight_pi_over_L (L : ℝ) (h : Held2) :
    (relativeTurn (cos (2 * π / L)) (sin (2 * π / L)))^[4] h =
      relativeTurn (cos (8 * π / L)) (sin (8 * π / L)) h := by
  rw [a_relative_turn_taken_n_times]
  congr 2 <;> push_cast <;> ring_nf

end APFSib.OurCarrier
