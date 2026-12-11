/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_under_the_knock_totals_add_at_the_meeting_and_parting_exactly_when_it_doubles_the_total_count_and_it_changes_the_count_at_an_arm_so_it_is_no_case_of_changing_no_count
title: Under the knock, totals add at the meeting and parting exactly when it doubles the total count. And it
 does change the count at an arm. So "pairs only" is no case of a process changing no count: it is the doubling.
inputs_revision: 2026-11-28.1. FOUNDATION_INPUTS is not consumed. No declared form is used.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's "Proceed" of 2026-12-03, 10:32 Pacific. This seat's note of 10:17, whose
 point 4 this file corrects: it said the meeting and parting "makes no count and loses none". Row 15 of the L1
 table, that each way's relay doubles the score, which is NOT THERE. This seat's files of 10:07 and 10:17.
status: PROVED from the files named. AN EQUIVALENCE AND A CONTROL, NOT A DERIVATION.
statement: in words.
 1. Where the quarter turn keeps the count, totals add at the meeting and parting exactly when the meeting and
    parting doubles the total count over the two arms.
 2. So there, the count has no three-way term exactly when the meeting and parting doubles the total count.
 3. With the sum of the squares as the count, the meeting and parting changes the count at the second arm.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_under_the_knock_a_count_is_of_pairs_only_exactly_when_totals_add_at_the_meeting_and_parting_of_two_arms_so_the_chain_joined_asks_pairs_only_as_a_count_that_a_process_keeps
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFSib.ChainJoined

open Matrix

/-- **Where the quarter turn keeps the count, totals add at the meeting and parting exactly when it doubles the
total count.** -/
theorem where_the_quarter_turn_keeps_the_count_totals_add_at_the_meeting_and_parting_exactly_when_it_doubles_the_total_count
    (S : ℝ × ℝ → ℝ) (hturn : ∀ z : ℝ × ℝ, S (-z.2, z.1) = S z) :
    TotalsAddAtTheMeetingAndParting S ↔
      ∀ w : Held, totalCount S (meetAndPart *ᵥ w) = 2 * totalCount S w := by
  have heven := APFSib.Chain.a_count_the_quarter_turn_keeps_counts_a_number_and_its_reverse_alike S hturn
  have e1 : ∀ w : Held, arm₁ (meetAndPart *ᵥ w) = (w 0 + w 2, w 1 + w 3) := by
    intro w
    simp [arm₁, meetAndPart, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have e2 : ∀ w : Held, arm₂ (meetAndPart *ᵥ w) = (w 0 - w 2, w 1 - w 3) := by
    intro w
    simp [arm₂, meetAndPart, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg]
  rw [totals_add_at_the_meeting_and_parting_exactly_when_the_sum_and_the_difference_count_as_the_two_alone]
  constructor
  · intro h w
    have h' : S (w 0 + w 2, w 1 + w 3) + S (w 0 - w 2, w 1 - w 3) =
        S (w 0, w 1) + S (w 0, w 1) + (S (w 2, w 3) + S (-(w 2, w 3))) := h (w 0, w 1) (w 2, w 3)
    rw [heven] at h'
    show S (arm₁ (meetAndPart *ᵥ w)) + S (arm₂ (meetAndPart *ᵥ w)) = 2 * (S (w 0, w 1) + S (w 2, w 3))
    rw [e1, e2]
    linarith
  · intro hd x y
    have hw := hd ![x.1, x.2, y.1, y.2]
    simp only [totalCount, e1, e2] at hw
    simp [arm₁, arm₂] at hw
    have hw' : S (x + y) + S (x - y) = 2 * (S x + S y) := hw
    rw [heven y]
    linarith

/-- **So there, the count has no three-way term exactly when the meeting and parting doubles the total
count.** -/
theorem where_the_quarter_turn_keeps_the_count_it_is_of_pairs_only_exactly_when_the_meeting_and_parting_doubles_the_total_count
    (S : ℝ × ℝ → ℝ) (hturn : ∀ z : ℝ × ℝ, S (-z.2, z.1) = S z) :
    (∀ a b c : ℝ × ℝ, S (a + b + c) + S a + S b + S c = S (a + b) + S (a + c) + S (b + c)) ↔
      ∀ w : Held, totalCount S (meetAndPart *ᵥ w) = 2 * totalCount S w :=
  (where_the_quarter_turn_keeps_the_count_totals_add_at_the_meeting_and_parting_exactly_when_the_count_is_of_pairs_only
    S hturn).symm.trans
    (where_the_quarter_turn_keeps_the_count_totals_add_at_the_meeting_and_parting_exactly_when_it_doubles_the_total_count
      S hturn)

/-- **With the sum of the squares as the count, the meeting and parting changes the count at the second
arm.** So it is not a process that changes no count. -/
theorem with_the_sum_of_the_squares_as_the_count_the_meeting_and_parting_changes_the_count_at_the_second_arm :
    ∃ w : Held, (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (arm₂ (meetAndPart *ᵥ w)) ≠
      (fun z : ℝ × ℝ => z.1 * z.1 + z.2 * z.2) (arm₂ w) := by
  refine ⟨![1, 0, 0, 0], ?_⟩
  simp [arm₂, meetAndPart, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

end APFSib.ChainJoined
