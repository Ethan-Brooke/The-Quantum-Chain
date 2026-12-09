/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_for_a_joiner_one_size_is_enough_if_its_corner_multiplies_every_weight_by_one_number_that_number_is_two_and_the_joiner_done_twice_is_the_reverse_and_losing_nothing_is_not_enough
title: For a joiner one size is enough. If doing nothing plus the joiner multiplies every weight by one and the
 same number, that number is two and the joiner done twice is the reverse. The same holds with an undoing in
 place of the weight. That the corner loses nothing is not enough: a control on two arms
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-04 08:19 Pacific: "Proceeded", read as "Proceed", to this seat's next
 step of 08:14: to trace "keeps the weight" back, and to test whether "loses nothing" is enough for the corner
 joining. A direction, NOT a ruling. This seat's note of 2026-12-03 on K3 in Paper 5's Supplement, for clauses 14
 and 15 (reversal is the inverse; Q2 represents reversal by the ledger adjoint). The builder's correction of
 2026-11-27 on clause 15 at the tie, for the word "similitude". This seat's two arms of 2026-12-03, imported.
status: Statements 1 to 3 are PROVED on their hypotheses, said of any ring of processes, and use no supplied
 definition. "No number but nought is its own reverse" is a hypothesis of each. The control is on SUPPLIED
 definitions (the two arms). NOT derived: that the corner joining multiplies every weight by one number, or that
 it is undone, up to one size, by the corner of the joiner's undoing.
statement: in words. The hand is a process that done twice is doing nothing. (1) What goes with the hand and
 also exchanges its two halves is nothing at all. (2) Take a joiner: a step that exchanges the halves of a hand
 which is its own turned-about, and that keeps the weight. If doing nothing plus the joiner multiplies every
 weight by one number, a number that goes with everything, then that number is two and the joiner done twice is
 the reverse. (3) The same with no weight: take a step that exchanges the halves and has an undoing. If doing
 nothing plus the undoing, after doing nothing plus the step, is a number that goes with everything, that
 number is two, the undoing is the reverse of the step, and the step done twice is the reverse. Control on two
 arms: a joiner that keeps the weight, goes with the common knock and turns the knock of the side round; its
 corner has an undoing, so it loses nothing; yet its corner multiplies the weight by no one number, and the
 joiner done twice is not the reverse.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_on_two_arms_the_knock_of_the_side_goes_with_the_common_knock_and_seen_along_the_next_axis_it_is_the_common_knock_on_one_arm_and_its_reverse_on_the_other
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFSib.OneSizeIsEnough

open Matrix APFSib.ChainJoined

/-- 1. What goes with the hand and also exchanges its two halves is nothing at all. -/
theorem what_goes_with_the_hand_and_also_exchanges_its_halves_is_nothing_at_all
    {E : Type*} [Ring E] (G D : E) (hG : G * G = 1) (hc : D * G = G * D) (ha : D * G = -(G * D))
    (h2 : ∀ x : E, x + x = 0 → x = 0) :
    D = 0 := by
  have hx : G * D = -(G * D) := by
    calc G * D = D * G := hc.symm
      _ = -(G * D) := ha
  have hGD : G * D = 0 := h2 _ (eq_neg_iff_add_eq_zero.mp hx)
  calc D = (G * G) * D := by rw [hG, one_mul]
    _ = G * (G * D) := by rw [mul_assoc]
    _ = 0 := by rw [hGD, mul_zero]

/-- 2. For a joiner that keeps the weight, one size is enough. -/
theorem if_the_corner_of_a_joiner_multiplies_every_weight_by_one_number_that_number_is_two_and_the_joiner_done_twice_is_the_reverse
    {E : Type*} [Ring E] [StarRing E] (G W m : E) (hG : G * G = 1) (hGs : star G = G)
    (hWG : W * G = -(G * W)) (h1 : star W * W = 1) (hm : ∀ x : E, m * x = x * m)
    (h : star (1 + W) * (1 + W) = m) (h2 : ∀ x : E, x + x = 0 → x = 0) :
    m = 2 ∧ W * W = -1 := by
  have hsWG : star W * G = -(G * star W) := by
    have h3 := congrArg star hWG
    rw [star_mul, star_neg, star_mul, hGs] at h3
    rw [h3, neg_neg]
  rw [star_add, star_one] at h
  have e : (1 + star W) * (1 + W) = 2 + (W + star W) := by
    calc (1 + star W) * (1 + W) = 1 + W + star W + star W * W := by noncomm_ring
      _ = (1 + 1) + (W + star W) := by rw [h1]; abel
      _ = 2 + (W + star W) := by rw [one_add_one_eq_two]
  rw [e] at h
  have hD : W + star W = m - 2 := by rw [← h, add_sub_cancel_left]
  have hc : (W + star W) * G = G * (W + star W) := by
    rw [hD, sub_mul, mul_sub, hm G, two_mul, mul_two]
  have ha : (W + star W) * G = -(G * (W + star W)) := by
    rw [add_mul, hWG, hsWG, mul_add, neg_add]
  have hD0 : W + star W = 0 :=
    what_goes_with_the_hand_and_also_exchanges_its_halves_is_nothing_at_all G (W + star W) hG hc ha h2
  constructor
  · rw [← h, hD0, add_zero]
  · have hs : star W = -W := by
      rw [add_comm] at hD0
      exact eq_neg_of_add_eq_zero_left hD0
    rw [hs, neg_mul] at h1
    exact neg_eq_iff_eq_neg.mp h1

/-- 3. The same with an undoing in place of the weight. -/
theorem if_the_corner_of_a_step_that_exchanges_the_halves_is_undone_up_to_one_size_by_the_corner_of_its_undoing_the_step_done_twice_is_the_reverse
    {E : Type*} [Ring E] (G W V m : E) (hG : G * G = 1) (hVW : V * W = 1) (hWV : W * V = 1)
    (hWG : W * G = -(G * W)) (hm : ∀ x : E, m * x = x * m)
    (h : (1 + V) * (1 + W) = m) (h2 : ∀ x : E, x + x = 0 → x = 0) :
    m = 2 ∧ V = -W ∧ W * W = -1 := by
  have hGW : G * W = -(W * G) := by rw [hWG, neg_neg]
  have hVG : V * G = -(G * V) := by
    calc V * G = V * G * (W * V) := by rw [hWV, mul_one]
      _ = V * (G * W) * V := by noncomm_ring
      _ = V * -(W * G) * V := by rw [hGW]
      _ = -((V * W) * (G * V)) := by noncomm_ring
      _ = -(G * V) := by rw [hVW, one_mul]
  have e : (1 + V) * (1 + W) = 2 + (W + V) := by
    calc (1 + V) * (1 + W) = 1 + W + V + V * W := by noncomm_ring
      _ = (1 + 1) + (W + V) := by rw [hVW]; abel
      _ = 2 + (W + V) := by rw [one_add_one_eq_two]
  rw [e] at h
  have hD : W + V = m - 2 := by rw [← h, add_sub_cancel_left]
  have hc : (W + V) * G = G * (W + V) := by
    rw [hD, sub_mul, mul_sub, hm G, two_mul, mul_two]
  have ha : (W + V) * G = -(G * (W + V)) := by
    rw [add_mul, hWG, hVG, mul_add, neg_add]
  have hD0 : W + V = 0 :=
    what_goes_with_the_hand_and_also_exchanges_its_halves_is_nothing_at_all G (W + V) hG hc ha h2
  have hV : V = -W := by
    rw [add_comm] at hD0
    exact eq_neg_of_add_eq_zero_left hD0
  refine ⟨?_, hV, ?_⟩
  · rw [← h, hD0, add_zero]
  · rw [hV, neg_mul] at hVW
    exact neg_eq_iff_eq_neg.mp hVW

/-- Control. On two arms: a joiner that keeps the weight, goes with the common knock and turns the knock of the
side round. Its corner has an undoing on both sides, so it loses nothing. Yet its corner multiplies the weight
by no one number, and the joiner done twice is not the reverse. -/
theorem control_a_joiner_whose_corner_loses_nothing_and_yet_multiplies_the_weight_by_no_one_number :
    (!![0, 0, 3/5, -4/5; 0, 0, 4/5, 3/5; 3/5, -4/5, 0, 0; 4/5, 3/5, 0, 0] : Proc)ᵀ
        * !![0, 0, 3/5, -4/5; 0, 0, 4/5, 3/5; 3/5, -4/5, 0, 0; 4/5, 3/5, 0, 0] = 1
      ∧ (!![0, 0, 3/5, -4/5; 0, 0, 4/5, 3/5; 3/5, -4/5, 0, 0; 4/5, 3/5, 0, 0] : Proc) * knockBoth
        = knockBoth * !![0, 0, 3/5, -4/5; 0, 0, 4/5, 3/5; 3/5, -4/5, 0, 0; 4/5, 3/5, 0, 0]
      ∧ (!![0, 0, 3/5, -4/5; 0, 0, 4/5, 3/5; 3/5, -4/5, 0, 0; 4/5, 3/5, 0, 0] : Proc)
          * (knockBoth * onArm₁ - knockBoth * onArm₂)
        = -((knockBoth * onArm₁ - knockBoth * onArm₂)
            * !![0, 0, 3/5, -4/5; 0, 0, 4/5, 3/5; 3/5, -4/5, 0, 0; 4/5, 3/5, 0, 0])
      ∧ (!![1/2, -3/8, 0, 5/8; 3/8, 1/2, -5/8, 0; 0, 5/8, 1/2, -3/8; -5/8, 0, 3/8, 1/2] : Proc)
          * (1 + !![0, 0, 3/5, -4/5; 0, 0, 4/5, 3/5; 3/5, -4/5, 0, 0; 4/5, 3/5, 0, 0]) = 1
      ∧ (1 + (!![0, 0, 3/5, -4/5; 0, 0, 4/5, 3/5; 3/5, -4/5, 0, 0; 4/5, 3/5, 0, 0] : Proc))
          * !![1/2, -3/8, 0, 5/8; 3/8, 1/2, -5/8, 0; 0, 5/8, 1/2, -3/8; -5/8, 0, 3/8, 1/2] = 1
      ∧ (1 + (!![0, 0, 3/5, -4/5; 0, 0, 4/5, 3/5; 3/5, -4/5, 0, 0; 4/5, 3/5, 0, 0] : Proc))ᵀ
          * (1 + !![0, 0, 3/5, -4/5; 0, 0, 4/5, 3/5; 3/5, -4/5, 0, 0; 4/5, 3/5, 0, 0])
        = !![2, 0, 6/5, 0; 0, 2, 0, 6/5; 6/5, 0, 2, 0; 0, 6/5, 0, 2]
      ∧ (!![0, 0, 3/5, -4/5; 0, 0, 4/5, 3/5; 3/5, -4/5, 0, 0; 4/5, 3/5, 0, 0] : Proc)
          * !![0, 0, 3/5, -4/5; 0, 0, 4/5, 3/5; 3/5, -4/5, 0, 0; 4/5, 3/5, 0, 0]
        = !![-7/25, -24/25, 0, 0; 24/25, -7/25, 0, 0; 0, 0, -7/25, -24/25; 0, 0, 24/25, -7/25] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, knockBoth, onArm₁, onArm₂] <;>
      norm_num)

end APFSib.OneSizeIsEnough
