/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_under_the_knock_a_count_is_of_pairs_only_exactly_when_totals_add_at_the_meeting_and_parting_of_two_arms_so_the_chain_joined_asks_pairs_only_as_a_count_that_a_process_keeps
title: Under the knock, a count is of pairs only exactly when totals add at the meeting and parting of two arms.
 So the chain joined can ask "pairs only" as a statement about counts after one process.
inputs_revision: 2026-11-28.1. FOUNDATION_INPUTS is not consumed. No declared form is used.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's "proceed" of 2026-12-03, 10:11 Pacific. The pull-back seat's tee-up of
 2026-11-19 on what is counted where two ways meet, which says of the pairs sentence that it "is adopted, not
 derived", and that gauge does not give it. The builder's row 274 (no three-way term with a thing and its
 opposite alike gives the parallelogram law) and his theorem that the law gives a symmetric biadditive form.
 This seat's rows 277, 278 and 281, the relay route. This seat's files of 10:07 on the chain joined.
status: PROVED from the files named. AN EQUIVALENCE, NOT A DERIVATION: "pairs only" is restated, not removed.
statement: in words.
 1. The parallelogram law gives a count with no three-way term. This is the converse of row 274.
 2. Totals add at the meeting and parting exactly when, for every two numbers, the count of the two added
    and the count of the first less the second together are twice the count of the first, with the count of
    the second and the count of its reverse.
 3. Where the quarter turn keeps the count, totals add at the meeting and parting exactly when the count has
    no three-way term.
 4. The chain joined, with "totals add at the meeting and parting" in the place of "pairs only".
note: What it does not show. That totals add. That the meeting and parting is a process of any context of the
 inputs, or keeps no record. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheMeetingAndPartingOfTwoArmsTheTotalCountOverTheArmsAndTotalsAddingAtTheMeetingAndParting
import Theorems.Thm_APFSib_the_chain_joined_on_two_arms_where_no_count_after_a_process_sees_the_common_knock_the_count_is_the_weight_and_the_knock_is_a_central_square_root_of_minus_one

set_option autoImplicit false

namespace APFSib.ChainJoined

open Matrix

/-- **The parallelogram law gives a count with no three-way term.** The converse of the builder's row 274. -/
theorem the_parallelogram_law_gives_a_count_with_no_three_way_term {M : Type} [AddCommGroup M]
    (q : M → ℝ) (hP : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) (a b c : M) :
    q (a + b + c) + q a + q b + q c = q (a + b) + q (a + c) + q (b + c) := by
  obtain ⟨B, -, hB⟩ := APFOne.ParallelogramThm.the_parallelogram_law_gives_a_symmetric_biadditive_form q hP
  simp only [← hB, map_add, AddMonoidHom.add_apply]
  ring

/-- **Totals add at the meeting and parting, in plain terms.** -/
theorem totals_add_at_the_meeting_and_parting_exactly_when_the_sum_and_the_difference_count_as_the_two_alone
    (S : ℝ × ℝ → ℝ) :
    TotalsAddAtTheMeetingAndParting S ↔
      ∀ x y : ℝ × ℝ, S (x + y) + S (x - y) = S x + S x + (S y + S (-y)) := by
  have e1 : ∀ w : Held, arm₁ (meetAndPart *ᵥ w) = (w 0 + w 2, w 1 + w 3) := by
    intro w
    simp [arm₁, meetAndPart, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have e2 : ∀ w : Held, arm₂ (meetAndPart *ᵥ w) = (w 0 - w 2, w 1 - w 3) := by
    intro w
    simp [arm₂, meetAndPart, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg]
  constructor
  · intro h x y
    have hw := h ![x.1, x.2, y.1, y.2]
    simp only [totalCount, e1, e2] at hw
    simp [firstAlone, secondAlone] at hw
    exact hw
  · intro h w
    have hxy := h (w 0, w 1) (w 2, w 3)
    simp only [totalCount, e1, e2]
    simpa [firstAlone, secondAlone] using hxy

/-- **Where the quarter turn keeps the count, totals add at the meeting and parting exactly when the count has
no three-way term.** -/
theorem where_the_quarter_turn_keeps_the_count_totals_add_at_the_meeting_and_parting_exactly_when_the_count_is_of_pairs_only
    (S : ℝ × ℝ → ℝ) (hturn : ∀ z : ℝ × ℝ, S (-z.2, z.1) = S z) :
    TotalsAddAtTheMeetingAndParting S ↔
      ∀ a b c : ℝ × ℝ, S (a + b + c) + S a + S b + S c = S (a + b) + S (a + c) + S (b + c) := by
  have heven := APFSib.Chain.a_count_the_quarter_turn_keeps_counts_a_number_and_its_reverse_alike S hturn
  rw [totals_add_at_the_meeting_and_parting_exactly_when_the_sum_and_the_difference_count_as_the_two_alone]
  constructor
  · intro h
    exact the_parallelogram_law_gives_a_count_with_no_three_way_term S
      (fun x y => by rw [h x y, heven y]; ring)
  · intro h3 x y
    have hP := APFOne.CrossingThm.no_three_way_term_and_a_thing_and_its_opposite_scoring_alike_give_the_parallelogram_law
      S h3 heven x y
    rw [hP, heven y]
    ring

/-- **The chain joined, with "totals add at the meeting and parting" in the place of "pairs only".** -/
theorem the_chain_joined_with_totals_adding_at_the_meeting_and_parting_in_the_place_of_pairs_only
    (S : ℝ × ℝ → ℝ) (P : Set Proc)
    (totals_add_at_the_meeting_and_parting : TotalsAddAtTheMeetingAndParting S)
    (not_below_nought : ∀ z, 0 ≤ S z)
    (scaling_down_scores_no_more : ∀ (t : ℝ) (z : ℝ × ℝ), 0 ≤ t → t ≤ 1 → S (t • z) ≤ S z)
    (the_unit_scores_something : S (1, 0) ≠ 0)
    (doing_nothing_is_a_process : (1 : Proc) ∈ P)
    (no_count_after_a_process_sees_the_common_knock : NoCountSeesTheCommonKnock S P) :
    (∀ a b : ℝ, S (a, b) = S (1, 0) * (a * a + b * b)) ∧
      knockBoth ∈ StarAlgebra.adjoin ℝ
        (effects P ∪ {knockBoth * onArm₁ + onArm₂, onArm₁ + knockBoth * onArm₂}) ∧
      (∀ b ∈ StarAlgebra.adjoin ℝ
        (effects P ∪ {knockBoth * onArm₁ + onArm₂, onArm₁ + knockBoth * onArm₂}),
        knockBoth * b = b * knockBoth) ∧
      knockBoth * knockBoth = -1 :=
  the_chain_joined_on_two_arms_the_count_is_the_weight_and_the_common_knock_is_a_central_square_root_of_minus_one
    S P
    ((where_the_quarter_turn_keeps_the_count_totals_add_at_the_meeting_and_parting_exactly_when_the_count_is_of_pairs_only
      S
      (where_no_count_sees_the_common_knock_and_doing_nothing_is_a_process_the_quarter_turn_keeps_the_count
        S P no_count_after_a_process_sees_the_common_knock doing_nothing_is_a_process)).1
      totals_add_at_the_meeting_and_parting)
    not_below_nought scaling_down_scores_no_more the_unit_scores_something doing_nothing_is_a_process
    no_count_after_a_process_sees_the_common_knock

end APFSib.ChainJoined
