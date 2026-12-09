/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_chain_joined_a_control_the_weight_with_every_process_that_goes_with_the_common_knock_meets_all_six_hypotheses_and_a_flip_of_one_part_of_one_arm_is_seen_at_the_meeting
title: Two controls on the chain joined. The weight, with every process that goes with the common knock, meets
 all six hypotheses. And with a process that turns over one part of one arm's number, the count at the meeting
 sees the common knock.
inputs_revision: 2026-11-28.1. FOUNDATION_INPUTS is not consumed. No declared form is used.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. This seat's file of the same hour on the chain joined (APFSib.ChainJoined).
status: PROVED. Controls on a SUPPLIED setting. The first shows the six hypotheses can be met together, by more
 than the process that does nothing. The second shows the hypothesis on the knock asks something: it fails for
 a class with a flip of one part.
statement: in words.
 1. The sum of the squares of the two parts, as the count, with the class of every table that goes with the
    common knock, meets all six hypotheses of the chain joined.
 2. That class holds each one-arm knock.
 3. With the sum of the squares as the count, a class holding the flip of the second part of the first arm
    does not meet "no count after a process sees the common knock".
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_chain_joined_on_two_arms_where_no_count_after_a_process_sees_the_common_knock_the_count_is_the_weight_and_the_knock_is_a_central_square_root_of_minus_one
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFSib.ChainJoinedControl

open Matrix APFSib.ChainJoined

/-- **The weight, with every process that goes with the common knock, meets all six hypotheses.** -/
theorem the_weight_with_every_process_that_goes_with_the_common_knock_meets_all_six_hypotheses :
    (∀ a b c : ℝ × ℝ,
      (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (a + b + c) + (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) a +
          (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) b + (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) c =
        (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (a + b) + (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (a + c) +
          (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (b + c)) ∧
    (∀ z : ℝ × ℝ, 0 ≤ (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) z) ∧
    (∀ (t : ℝ) (z : ℝ × ℝ), 0 ≤ t → t ≤ 1 →
      (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (t • z) ≤ (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) z) ∧
    (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (1, 0) ≠ 0 ∧
    (1 : Proc) ∈ {p : Proc | p * knockBoth = knockBoth * p} ∧
    NoCountSeesTheCommonKnock (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2)
      {p : Proc | p * knockBoth = knockBoth * p} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  · intro z
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  · intro t z h0 h1
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have ht : t * t ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 ht) (add_nonneg (mul_self_nonneg z.1) (mul_self_nonneg z.2))]
  · norm_num
  · simp
  · intro p hp w
    have hc : p *ᵥ (knockBoth *ᵥ w) = knockBoth *ᵥ (p *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hp]
    rw [hc]
    generalize p *ᵥ w = v
    have e1 : arm₁ (knockBoth *ᵥ v) = (-(v 1), v 0) := by
      simp [arm₁, knockBoth, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have e2 : arm₂ (knockBoth *ᵥ v) = (-(v 3), v 2) := by
      simp [arm₂, knockBoth, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have e3 : meet (knockBoth *ᵥ v) = (-(v 1) + -(v 3), v 0 + v 2) := by
      simp [meet, knockBoth, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [e1, e2, e3]
    refine ⟨?_, ?_, ?_⟩
    · show -(v 1) * -(v 1) + v 0 * v 0 = v 0 * v 0 + v 1 * v 1
      ring
    · show -(v 3) * -(v 3) + v 2 * v 2 = v 2 * v 2 + v 3 * v 3
      ring
    · show (-(v 1) + -(v 3)) * (-(v 1) + -(v 3)) + (v 0 + v 2) * (v 0 + v 2) =
        (v 0 + v 2) * (v 0 + v 2) + (v 1 + v 3) * (v 1 + v 3)
      ring

/-- **That class holds each one-arm knock.** -/
theorem each_one_arm_knock_goes_with_the_common_knock :
    (knockBoth * onArm₁ + onArm₂) * knockBoth = knockBoth * (knockBoth * onArm₁ + onArm₂) ∧
    (onArm₁ + knockBoth * onArm₂) * knockBoth = knockBoth * (onArm₁ + knockBoth * onArm₂) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [knockBoth, onArm₁, onArm₂, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [knockBoth, onArm₁, onArm₂, Matrix.mul_apply, Fin.sum_univ_four]

/-- **A flip of one part of one arm is seen at the meeting.** -/
theorem with_a_flip_of_one_part_of_one_arm_the_count_at_the_meeting_sees_the_common_knock
    (P : Set Proc) (hflip : (!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Proc) ∈ P) :
    ¬ NoCountSeesTheCommonKnock (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) P := by
  intro h
  have h3 := (h _ hflip ![1, 0, 1, 0]).2.2
  simp [meet, knockBoth, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h3

end APFSib.ChainJoinedControl
