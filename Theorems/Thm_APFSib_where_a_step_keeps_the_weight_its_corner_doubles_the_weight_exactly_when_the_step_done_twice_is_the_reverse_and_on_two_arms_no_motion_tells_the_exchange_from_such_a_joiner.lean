/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_where_a_step_keeps_the_weight_its_corner_doubles_the_weight_exactly_when_the_step_done_twice_is_the_reverse_and_on_two_arms_no_motion_tells_the_exchange_from_such_a_joiner
title: What fixes a joiner done twice. Where a step keeps the weight, doing nothing plus the step doubles the
 weight exactly when the step done twice is the reverse. On two arms the exchange of the arms is the common
 knock after a joiner that done twice is the reverse, so a motion from doing nothing does not tell the two
 apart; the corner does
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-04 07:59 Pacific: "Proceed", to this seat's next step: to go after the
 one thing the morning's derivation still took, that the joiner done twice is the reverse, by the builder's
 pass 350 (a motion from doing nothing that keeps the weight). A direction, NOT a ruling. The builder's pass 350
 read in its header: it is said of the real plane of one two-part number, and says a path through complex
 tables is not covered. This seat's two arms of 2026-12-03, imported.
status: Statements 1 and 2 are PROVED on their hypotheses, said of any ring of processes with a turning-about
 (an adjoint), and use no supplied definition. "Keeps the weight" is typed as: the step's turned-about, after
 the step, is doing nothing. The controls are on SUPPLIED definitions (the two arms), with the table turned
 about its diagonal as the turning-about. NOT typed: that the mixes of control 4 change continuously, which is
 what would make them a motion. NOT derived: that doing nothing plus the joiner keeps the weight up to its size.
statement: in words. (1) A step that keeps the weight and done twice is the reverse has the reverse of itself as
 its turned-about. (2) Where a step keeps the weight, doing nothing plus the step doubles the weight exactly
 when the step done twice is the reverse. Controls on two arms. (c1) The exchange of the arms keeps the weight,
 and doing nothing plus the exchange, after doing nothing less the exchange, is nothing at all: its corner
 loses what the exchange reverses. (c2) The exchange with one arm reversed keeps the weight and its corner
 doubles the weight. (c3) The exchange of the arms is the common knock after the reverse of the common knock
 after the exchange; that last keeps the weight, done twice is the reverse, goes with the common knock, and
 turns the knock of the side round, so it is a joiner, and by statement 2 its corner doubles the weight. (c4) Every mix of doing nothing and the common knock, and every mix of doing nothing and
 that joiner, with numbers a and b, multiplies the weight by a squared plus b squared.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_on_two_arms_the_knock_of_the_side_goes_with_the_common_knock_and_seen_along_the_next_axis_it_is_the_common_knock_on_one_arm_and_its_reverse_on_the_other
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFSib.TheJoinerTwice

open Matrix APFSib.ChainJoined

/-- 1. A step that keeps the weight and done twice is the reverse has the reverse of itself as its
turned-about. -/
theorem a_step_that_keeps_the_weight_and_done_twice_is_the_reverse_has_its_reverse_as_its_turned_about
    {E : Type*} [Ring E] [StarRing E] (W : E) (h1 : star W * W = 1) (hW : W * W = -1) :
    star W = -W := by
  calc star W = star W * (W * -W) := by rw [mul_neg, hW, neg_neg, mul_one]
    _ = (star W * W) * -W := by rw [mul_assoc]
    _ = -W := by rw [h1, one_mul]

/-- 2. Where a step keeps the weight, doing nothing plus the step doubles the weight exactly when the step done
twice is the reverse. -/
theorem where_a_step_keeps_the_weight_its_corner_doubles_the_weight_exactly_when_the_step_done_twice_is_the_reverse
    {E : Type*} [Ring E] [StarRing E] (W : E) (h1 : star W * W = 1) :
    star (1 + W) * (1 + W) = 2 ↔ W * W = -1 := by
  constructor
  · intro h
    rw [star_add, star_one] at h
    have e : (1 + star W) * (1 + W) = 2 + (W + star W) := by
      calc (1 + star W) * (1 + W) = 1 + W + star W + star W * W := by noncomm_ring
        _ = (1 + 1) + (W + star W) := by rw [h1]; abel
        _ = 2 + (W + star W) := by rw [one_add_one_eq_two]
    rw [e] at h
    have h0 : W + star W = 0 := add_left_cancel (a := (2 : E)) (by rw [h, add_zero])
    have hs : star W = -W := by
      rw [add_comm] at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [hs, neg_mul] at h1
    exact neg_eq_iff_eq_neg.mp h1
  · intro hW
    have hs : star W = -W :=
      a_step_that_keeps_the_weight_and_done_twice_is_the_reverse_has_its_reverse_as_its_turned_about W h1 hW
    rw [star_add, star_one, hs]
    calc (1 + -W) * (1 + W) = 1 - W * W := by noncomm_ring
      _ = 2 := by rw [hW, sub_neg_eq_add, one_add_one_eq_two]

/-- Control 1. The exchange of the arms keeps the weight, and its corner loses what the exchange reverses. -/
theorem control_the_exchange_of_the_arms_keeps_the_weight_and_its_corner_loses_what_the_exchange_reverses :
    (!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc)ᵀ
        * !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] = 1
      ∧ (1 + (!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc))
          * (1 - !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]) = 0 := by
  refine ⟨?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply])

/-- Control 2. The exchange with one arm reversed keeps the weight and its corner doubles the weight. -/
theorem control_the_exchange_with_one_arm_reversed_keeps_the_weight_and_its_corner_doubles_the_weight :
    (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc)ᵀ
        * !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] = 1
      ∧ (1 + (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc))ᵀ
          * (1 + !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0])
        = !![2, 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2] := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply] <;> norm_num

/-- Control 3. The exchange of the arms is the common knock after a joiner that keeps the weight, done twice is
the reverse, and whose corner doubles the weight. That joiner is the reverse of the common knock after the
exchange, written as one table. -/
theorem control_the_exchange_of_the_arms_is_the_common_knock_after_a_joiner_that_done_twice_is_the_reverse :
    (!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] : Proc)
        = knockBoth * !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]
      ∧ (!![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0] : Proc)
        = -(knockBoth * !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0])
      ∧ (!![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0] : Proc)
          * !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0] = -1
      ∧ (!![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0] : Proc)ᵀ
          * !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0] = 1
      ∧ (!![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0] : Proc) * knockBoth
        = knockBoth * !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]
      ∧ (!![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0] : Proc)
          * (knockBoth * onArm₁ - knockBoth * onArm₂)
        = -((knockBoth * onArm₁ - knockBoth * onArm₂)
            * !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, knockBoth, onArm₁, onArm₂])

/-- Control 4. Every mix of doing nothing and the common knock, and every mix of doing nothing and the joiner of
control 3, multiplies the weight by the sum of the squares of its two numbers. -/
theorem control_every_mix_of_doing_nothing_and_either_knock_multiplies_the_weight_by_the_sum_of_two_squares
    (a b : ℝ) :
    (a • (1 : Proc) + b • knockBoth)ᵀ * (a • (1 : Proc) + b • knockBoth) = (a * a + b * b) • (1 : Proc)
      ∧ (a • (1 : Proc) + b • !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0])ᵀ
          * (a • (1 : Proc) + b • !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0])
        = (a * a + b * b) • (1 : Proc) := by
  refine ⟨?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, knockBoth] <;> ring)

end APFSib.TheJoinerTwice
