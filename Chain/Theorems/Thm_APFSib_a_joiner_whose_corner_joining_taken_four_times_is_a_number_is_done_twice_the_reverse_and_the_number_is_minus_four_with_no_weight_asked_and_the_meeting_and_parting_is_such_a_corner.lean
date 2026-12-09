/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_a_joiner_whose_corner_joining_taken_four_times_is_a_number_is_done_twice_the_reverse_and_the_number_is_minus_four_with_no_weight_asked_and_the_meeting_and_parting_is_such_a_corner
title: Four corners are the reverse. A joiner of the two halves whose corner joining, taken four times, is a
 number: the joiner done twice is the reverse, and that number is minus four. No weight is asked. On two arms
 the meeting and parting of 3 December is the exchange after such a corner joining
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-04 09:02 Pacific: "Proceed", to this seat's reply of 08:56, whose next
 step was the one-page statement of the top question and which said the lead of chain index version 5,
 section 5, would be typed only on his word. This seat reads his word as covering the lead. A direction, NOT a
 ruling. The builder's pass 60 (`Thm_APFPaper6_fully_round_forces_the_eighth_turn`), by its title and this
 seat's index row: for a way's corner, "once fully round is the reverse" gives the eighth turn. This file is of
 a kind with it and was not compared with it line by line. This seat's two arms and its meeting and parting of
 2026-12-03, imported.
status: Statements 1 to 4 are PROVED on their hypotheses, said of any ring of processes, and use no supplied
 definition. "A number" is typed only as: it goes with the mirror of the halves. Statements 5 to 7 are on
 SUPPLIED definitions (the two arms; the meeting and parting). NOT derived: that four corner joinings in a row
 are a number. NOT typed: that the ruled hold of 2026-11-20 21:31 HST, the quarter turn of the headings, is the
 corner joining done once; that is a reading. NOT typed: eight in a row in place of four.
statement: in words. Let the mirror of the halves done twice be doing nothing, and let a joiner turn the mirror
 round, which is to exchange the halves. (1) The mirror takes the corner joining through the joiner to the
 corner joining through its reverse. (2) What the mirror carries across a number that goes with it is that
 number. (3) Where a step done twice is the reverse, its corner joining taken four times is minus four. (4) If
 the joiner has an undoing, no number but nought is its own reverse, and the corner joining taken four times is
 a number, then the joiner done twice is the reverse and the number is minus four. On two arms. (5) The corner
 joining through the exchange with one arm reversed, taken four times, is minus four. (6) The meeting and
 parting is the exchange of the arms after that corner joining. (7) Control. The step that takes the second
 arm's number to the first and the first arm's number, knocked, to the second goes with the common knock,
 exchanges the arms, keeps the weight, done twice is the common knock, and its corner joining has an undoing;
 the common knock taken four times is doing nothing, so the step comes back in eight; yet its corner joining
 taken four times is a table with nought on its diagonal, so it is no number, and the step done twice is not
 the reverse.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheMeetingAndPartingOfTwoArmsTheTotalCountOverTheArmsAndTotalsAddingAtTheMeetingAndParting
import Theorems.Thm_APFSib_on_two_arms_the_knock_of_the_side_goes_with_the_common_knock_and_seen_along_the_next_axis_it_is_the_common_knock_on_one_arm_and_its_reverse_on_the_other
import Mathlib.Algebra.Group.Semiconj.Defs
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace APFSib.FourCornersAreTheReverse

open Matrix APFSib.ChainJoined

/-- 1. The mirror of the halves takes the corner joining through a joiner to the corner joining through its
reverse. -/
theorem the_mirror_of_the_halves_takes_the_corner_through_a_joiner_to_the_corner_through_its_reverse
    {E : Type*} [Ring E] (G W : E) (hWG : W * G = -(G * W)) :
    G * (1 + W) = (1 - W) * G := by
  rw [mul_add, sub_mul, mul_one, one_mul, hWG, sub_neg_eq_add]

/-- 2. What the mirror carries across a number that goes with it is that number. -/
theorem what_the_mirror_carries_across_a_number_that_goes_with_it_is_that_number
    {E : Type*} [Ring E] (G m q : E) (hG : G * G = 1) (hmG : m * G = G * m) (e : G * m = q * G) :
    q = m := by
  calc q = q * (G * G) := by rw [hG, mul_one]
    _ = q * G * G := by rw [mul_assoc]
    _ = G * m * G := by rw [e]
    _ = m * G * G := by rw [hmG]
    _ = m := by rw [mul_assoc, hG, mul_one]

/-- 3. Where a step done twice is the reverse, its corner joining taken four times is minus four. -/
theorem where_a_step_done_twice_is_the_reverse_its_corner_joining_taken_four_times_is_minus_four
    {E : Type*} [Ring E] (W : E) (hWW : W * W = -1) :
    (1 + W) * (1 + W) * ((1 + W) * (1 + W)) = -(1 + 1 + 1 + 1) := by
  have h : (1 + W) * (1 + W) = W + W := by
    calc (1 + W) * (1 + W) = 1 + W * W + (W + W) := by noncomm_ring
      _ = W + W := by rw [hWW]; abel
  rw [h]
  calc (W + W) * (W + W) = W * W + W * W + (W * W + W * W) := by noncomm_ring
    _ = -(1 + 1 + 1 + 1) := by rw [hWW]; abel

/-- 4. **Four corners are the reverse.** A joiner that has an undoing and whose corner joining, taken four
times, is a number: done twice it is the reverse, and the number is minus four. -/
theorem a_joiner_whose_corner_joining_taken_four_times_is_a_number_done_twice_is_the_reverse_and_the_number_is_minus_four
    {E : Type*} [Ring E] (G W V m : E) (hG : G * G = 1) (hWG : W * G = -(G * W)) (hVW : V * W = 1)
    (hmG : m * G = G * m) (h4 : (1 + W) * (1 + W) * ((1 + W) * (1 + W)) = m)
    (h2 : ∀ x : E, x + x = 0 → x = 0) :
    W * W = -1 ∧ m = -(1 + 1 + 1 + 1) := by
  have hsc : SemiconjBy G (1 + W) (1 - W) :=
    the_mirror_of_the_halves_takes_the_corner_through_a_joiner_to_the_corner_through_its_reverse G W hWG
  have e := ((hsc.mul_right hsc).mul_right (hsc.mul_right hsc)).eq
  rw [h4] at e
  have hQ : (1 - W) * (1 - W) * ((1 - W) * (1 - W)) = m :=
    what_the_mirror_carries_across_a_number_that_goes_with_it_is_that_number G m _ hG hmG e
  have hd : W * (1 + W * W) + W * (1 + W * W) + W * (1 + W * W) + W * (1 + W * W)
      + (W * (1 + W * W) + W * (1 + W * W) + W * (1 + W * W) + W * (1 + W * W)) = 0 := by
    have h0 : (1 + W) * (1 + W) * ((1 + W) * (1 + W)) - (1 - W) * (1 - W) * ((1 - W) * (1 - W)) = 0 := by
      rw [h4, hQ, sub_self]
    rw [← h0]
    noncomm_ring
  have hT4 : W * (1 + W * W) + W * (1 + W * W) + W * (1 + W * W) + W * (1 + W * W) = 0 := h2 _ hd
  have hT2 : W * (1 + W * W) + W * (1 + W * W) = 0 := by
    apply h2
    rw [← add_assoc]
    exact hT4
  have hT : W * (1 + W * W) = 0 := h2 _ hT2
  have h1 : 1 + W * W = 0 := by
    calc 1 + W * W = V * W * (1 + W * W) := by rw [hVW, one_mul]
      _ = V * (W * (1 + W * W)) := by rw [mul_assoc]
      _ = 0 := by rw [hT, mul_zero]
  have hWW : W * W = -1 := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h1
  refine ⟨hWW, ?_⟩
  rw [← h4]
  exact where_a_step_done_twice_is_the_reverse_its_corner_joining_taken_four_times_is_minus_four W hWW

/-- 5. On two arms the corner joining through the exchange with one arm reversed, taken four times, is minus
four. -/
theorem on_two_arms_the_corner_joining_through_the_exchange_with_one_arm_reversed_taken_four_times_is_minus_four :
    (1 + (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc))
        * (1 + !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0])
        * ((1 + (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc))
          * (1 + !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]))
      = !![-4, 0, 0, 0; 0, -4, 0, 0; 0, 0, -4, 0; 0, 0, 0, -4] := by
  have h : (1 + (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc))
        * (1 + !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0])
      = !![0, 0, -2, 0; 0, 0, 0, -2; 2, 0, 0, 0; 0, 2, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- 6. The meeting and parting of 3 December is the exchange of the arms after the corner joining through the
exchange with one arm reversed. -/
theorem the_meeting_and_parting_is_the_exchange_of_the_arms_after_the_corner_joining_through_the_exchange_with_one_arm_reversed :
    meetAndPart = (!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc)
        * (1 + !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, meetAndPart]

/-- 7. Control. A joiner of the arms that keeps the weight and comes back in eight, whose corner joining has an
undoing, and whose corner joining taken four times is no number. Done twice it is the common knock. -/
theorem control_a_joiner_that_keeps_the_weight_and_comes_back_in_eight_whose_corner_joining_taken_four_times_is_no_number :
    (!![0, 0, 1, 0; 0, 0, 0, 1; 0, -1, 0, 0; 1, 0, 0, 0] : Proc) * knockBoth
        = knockBoth * !![0, 0, 1, 0; 0, 0, 0, 1; 0, -1, 0, 0; 1, 0, 0, 0]
      ∧ (!![0, 0, 1, 0; 0, 0, 0, 1; 0, -1, 0, 0; 1, 0, 0, 0] : Proc) * (onArm₁ - onArm₂)
        = -((onArm₁ - onArm₂) * !![0, 0, 1, 0; 0, 0, 0, 1; 0, -1, 0, 0; 1, 0, 0, 0])
      ∧ (!![0, 0, 1, 0; 0, 0, 0, 1; 0, -1, 0, 0; 1, 0, 0, 0] : Proc)ᵀ
          * !![0, 0, 1, 0; 0, 0, 0, 1; 0, -1, 0, 0; 1, 0, 0, 0] = 1
      ∧ (!![0, 0, 1, 0; 0, 0, 0, 1; 0, -1, 0, 0; 1, 0, 0, 0] : Proc)
          * !![0, 0, 1, 0; 0, 0, 0, 1; 0, -1, 0, 0; 1, 0, 0, 0] = knockBoth
      ∧ knockBoth * knockBoth * (knockBoth * knockBoth) = 1
      ∧ (!![1, 0, 1, 0; 0, 1, 0, 1; 0, -1, 1, 0; 1, 0, 0, 1] : Proc)
          = 1 + !![0, 0, 1, 0; 0, 0, 0, 1; 0, -1, 0, 0; 1, 0, 0, 0]
      ∧ (!![1, 0, 1, 0; 0, 1, 0, 1; 0, -1, 1, 0; 1, 0, 0, 1] : Proc)
          * !![1/2, -1/2, -1/2, 1/2; 1/2, 1/2, -1/2, -1/2; 1/2, 1/2, 1/2, -1/2; -1/2, 1/2, 1/2, 1/2] = 1
      ∧ (!![1, 0, 1, 0; 0, 1, 0, 1; 0, -1, 1, 0; 1, 0, 0, 1] : Proc)
          * !![1, 0, 1, 0; 0, 1, 0, 1; 0, -1, 1, 0; 1, 0, 0, 1]
        = !![1, -1, 2, 0; 1, 1, 0, 2; 0, -2, 1, -1; 2, 0, 1, 1]
      ∧ (!![1, -1, 2, 0; 1, 1, 0, 2; 0, -2, 1, -1; 2, 0, 1, 1] : Proc)
          * !![1, -1, 2, 0; 1, 1, 0, 2; 0, -2, 1, -1; 2, 0, 1, 1]
        = !![0, -6, 4, -4; 6, 0, 4, 4; -4, -4, 0, -6; 4, -4, 6, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, knockBoth, onArm₁, onArm₂] <;>
      norm_num)

end APFSib.FourCornersAreTheReverse
