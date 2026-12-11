/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_chain_joined_on_two_arms_where_no_count_after_a_process_sees_the_common_knock_the_count_is_the_weight_and_the_knock_is_a_central_square_root_of_minus_one
title: The chain joined, on two arms. Where no count after a process sees the common knock, the count is the
 weight, the readings of the effects are the counts, and the common knock is a central square root of minus
 one of the algebra that the effects and the two one-arm knocks generate.
inputs_revision: 2026-11-28.1. FOUNDATION_INPUTS is not consumed. No declared form is used.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's word of 2026-12-03, 09:58 Pacific, to proceed. This seat's chain
 statement of 09:42 (APFSib.Chain), whose two ends this file joins. This seat's result of this morning with no
 block (APFSib.ComplexFromPhasesNoBlock). The carrier of 2026-11-13 and this seat's note of 08:56. CHAIN,
 version 2, join 2.
status: PROVED from the files named, in a SUPPLIED setting: two arms, real tables as processes, and counts at
 each arm and at the meeting. The class of processes is any set of tables that holds the one that does nothing.
the_calls_as_hypotheses: pairs_only is C5 and C15. not_below_nought is row 6 of the L1 table.
 scaling_down_scores_no_more is row 16. the_unit_scores_something is row 9, that epsilon is not nought.
 doing_nothing_is_a_process stands where B06 has "some protocol draws no distinction".
 no_count_after_a_process_sees_the_common_knock is U1 in full, with C9: it is the one hypothesis about the turn.
what_became_a_theorem: that the quarter turn keeps the count at one place; that the turn done twice is minus
 the unit; that an effect is its own adjoint; that the readings tell such tables apart; that each arm is an
 effect and the two are the whole; that the turn is undone by its adjoint; that the reading of an effect is the
 count after its process.
the_calls_in_the_types: STILL IN THE TYPES AND NOT IN THE HYPOTHESIS LIST. C6, a two-part number. U2, numbers
 add and cancel, and a process respects that: a process is a real table. U3, the transfer: a count is a
 function of the number at the place alone.
statement: in words.
 1. The common knock done twice is minus the unit, and it is undone by its adjoint.
 2. The two arms are the whole, and each place is its own adjoint.
 3. The form of each place on what is held is the sum of the squares of the two parts of the number there.
 4. The form of a table after a process is its form on what the process leaves.
 5. Where no count sees the common knock and doing nothing is a process, the quarter turn keeps the count.
 6. The readings tell apart tables that are their own adjoints.
 7. Where the count is the weight, the reading of an effect is the count after its process, at each place.
 8. The chain joined: the count is the weight; the common knock lies in the algebra that the effects and the
    two one-arm knocks generate, commutes with all of it, and done twice is minus the unit.
note: What it does not show. That any hypothesis follows from the six inputs. That the processes of a context
 of the inputs are real tables, or that its counts are at such places. That what holds on two arms holds on
 more. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born
 is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoArmsEachHoldingATwoPartNumberTheCommonKnockTheCountsAfterAProcessAsEffectsAndTheirReadings
import Theorems.Thm_APFSib_the_chain_as_one_statement_a_knock_turns_the_modulators_outputs_a_quarter_a_count_of_pairs_the_turn_keeps_is_the_weight_and_the_turn_is_a_central_square_root_of_minus_one
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace APFSib.ChainJoined

open Matrix

/-- **The common knock done twice is minus the unit.** Link D with C4, as a theorem of the knock as written. -/
theorem the_common_knock_done_twice_is_minus_the_unit : knockBoth * knockBoth = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [knockBoth, Matrix.mul_apply, Fin.sum_univ_four]

/-- **The common knock is undone by its adjoint.** -/
theorem the_common_knock_is_undone_by_its_adjoint :
    star knockBoth * knockBoth = 1 ∧ knockBoth * star knockBoth = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [knockBoth, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [knockBoth, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_apply]

/-- **The two arms are the whole.** -/
theorem the_two_arms_are_the_whole : onArm₁ + onArm₂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [onArm₁, onArm₂]

/-- **Each place is its own adjoint.** -/
theorem each_place_is_its_own_adjoint :
    star onArm₁ = onArm₁ ∧ star onArm₂ = onArm₂ ∧ star atMeeting = atMeeting := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [onArm₁, Matrix.star_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [onArm₂, Matrix.star_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [atMeeting, Matrix.star_apply]

/-- **The form of the first arm is the sum of the squares of its two parts.** -/
theorem the_form_of_the_first_arm_is_the_sum_of_the_squares_of_its_two_parts (v : Held) :
    v ⬝ᵥ onArm₁ *ᵥ v = v 0 * v 0 + v 1 * v 1 := by
  simp [onArm₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- **The form of the second arm is the sum of the squares of its two parts.** -/
theorem the_form_of_the_second_arm_is_the_sum_of_the_squares_of_its_two_parts (v : Held) :
    v ⬝ᵥ onArm₂ *ᵥ v = v 2 * v 2 + v 3 * v 3 := by
  simp [onArm₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- **The form of the meeting is the sum of the squares of the two parts of the number at the meeting.** -/
theorem the_form_of_the_meeting_is_the_sum_of_the_squares_of_the_two_parts_of_the_number_there (v : Held) :
    v ⬝ᵥ atMeeting *ᵥ v = (v 0 + v 2) * (v 0 + v 2) + (v 1 + v 3) * (v 1 + v 3) := by
  simp [atMeeting, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- **The form of a table after a process is its form on what the process leaves.** -/
theorem the_form_of_a_table_after_a_process_is_its_form_on_what_the_process_leaves (p e : Proc)
    (w : Held) : w ⬝ᵥ (star p * e * p) *ᵥ w = (p *ᵥ w) ⬝ᵥ e *ᵥ (p *ᵥ w) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, mul_assoc,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]

/-- **Where no count sees the common knock and doing nothing is a process, the quarter turn keeps the
count.** U1 at one place is an instance of U1 in full. -/
theorem where_no_count_sees_the_common_knock_and_doing_nothing_is_a_process_the_quarter_turn_keeps_the_count
    (S : ℝ × ℝ → ℝ) (P : Set Proc) (hU : NoCountSeesTheCommonKnock S P) (h1 : (1 : Proc) ∈ P)
    (z : ℝ × ℝ) : S (-z.2, z.1) = S z := by
  have h := (hU 1 h1 ![z.1, z.2, 0, 0]).1
  simpa [arm₁, knockBoth, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h

/-- **The readings tell apart tables that are their own adjoints.** -/
theorem the_readings_tell_apart_tables_that_are_their_own_adjoints (c : ℝ) (hc : c ≠ 0) (a b : Proc)
    (ha : star a = a) (hb : star b = b)
    (h : ∀ w : Held, c * (w ⬝ᵥ a *ᵥ w) = c * (w ⬝ᵥ b *ᵥ w)) : a = b := by
  have h' : ∀ w : Held, w ⬝ᵥ a *ᵥ w = w ⬝ᵥ b *ᵥ w := fun w => mul_left_cancel₀ hc (h w)
  have ent : ∀ (M : Proc) (i j : Fin 4), Pi.single i 1 ⬝ᵥ M *ᵥ Pi.single j 1 = M i j := by
    intro M i j
    rw [Matrix.mulVec_single_one, single_one_dotProduct]
    rfl
  have sym : ∀ M : Proc, star M = M → ∀ i j, M j i = M i j := by
    intro M hM i j
    have hij := congrFun (congrFun hM i) j
    simpa [Matrix.star_apply] using hij
  ext i j
  have hii := h' (Pi.single i 1)
  have hjj := h' (Pi.single j 1)
  have hij := h' (Pi.single i 1 + Pi.single j 1)
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, ent] at hii hjj hij
  have sa := sym a ha i j
  have sb := sym b hb i j
  linarith

/-- **Where the count is the weight, the reading of an effect is the count after its process.** At each of
the three places. -/
theorem where_the_count_is_the_weight_the_reading_of_an_effect_is_the_count_after_its_process
    (S : ℝ × ℝ → ℝ) (hW : ∀ a b : ℝ, S (a, b) = S (1, 0) * (a * a + b * b)) (p : Proc) (w : Held) :
    S (1, 0) * (w ⬝ᵥ (star p * onArm₁ * p) *ᵥ w) = S (arm₁ (p *ᵥ w)) ∧
    S (1, 0) * (w ⬝ᵥ (star p * onArm₂ * p) *ᵥ w) = S (arm₂ (p *ᵥ w)) ∧
    S (1, 0) * (w ⬝ᵥ (star p * atMeeting * p) *ᵥ w) = S (meet (p *ᵥ w)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [the_form_of_a_table_after_a_process_is_its_form_on_what_the_process_leaves,
      the_form_of_the_first_arm_is_the_sum_of_the_squares_of_its_two_parts]
    exact (hW _ _).symm
  · rw [the_form_of_a_table_after_a_process_is_its_form_on_what_the_process_leaves,
      the_form_of_the_second_arm_is_the_sum_of_the_squares_of_its_two_parts]
    exact (hW _ _).symm
  · rw [the_form_of_a_table_after_a_process_is_its_form_on_what_the_process_leaves,
      the_form_of_the_meeting_is_the_sum_of_the_squares_of_the_two_parts_of_the_number_there]
    exact (hW _ _).symm

/-- **The chain joined, on two arms.** From pairs only, not below nought, scaling down, a unit that scores
something, doing nothing as a process, and no count after a process seeing the common knock: the count is the
weight, and the common knock lies in the algebra that the effects and the two one-arm knocks generate,
commutes with all of it, and done twice is minus the unit. -/
theorem the_chain_joined_on_two_arms_the_count_is_the_weight_and_the_common_knock_is_a_central_square_root_of_minus_one
    (S : ℝ × ℝ → ℝ) (P : Set Proc)
    (pairs_only : ∀ a b c : ℝ × ℝ,
      S (a + b + c) + S a + S b + S c = S (a + b) + S (a + c) + S (b + c))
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
      knockBoth * knockBoth = -1 := by
  have hturn :=
    where_no_count_sees_the_common_knock_and_doing_nothing_is_a_process_the_quarter_turn_keeps_the_count
      S P no_count_after_a_process_sees_the_common_knock doing_nothing_is_a_process
  have hW :=
    APFSib.Chain.a_count_of_pairs_only_that_the_quarter_turn_keeps_never_below_nought_and_not_raised_by_scaling_down_is_the_weight
      S pairs_only hturn not_below_nought scaling_down_scores_no_more
  have hplace : ∀ g ∈ ({onArm₁, onArm₂, atMeeting} : Set Proc), star g = g := by
    intro g hg
    rcases hg with rfl | rfl | rfl
    · exact each_place_is_its_own_adjoint.1
    · exact each_place_is_its_own_adjoint.2.1
    · exact each_place_is_its_own_adjoint.2.2
  have hcentral :=
    APFSib.ComplexFromPhasesNoBlock.the_turn_lies_in_the_generated_algebra_and_commutes_with_all_of_it_with_no_use_of_statement_three
      (readings (S (1, 0))) (effects P) knockBoth onArm₁ onArm₂
      (by
        rintro e ⟨p, -, g, hg, rfl⟩
        rw [star_mul, star_mul, star_star, hplace g hg, mul_assoc])
      (by
        intro a b ha hb h
        exact the_readings_tell_apart_tables_that_are_their_own_adjoints (S (1, 0))
          the_unit_scores_something a b ha hb (fun w => h _ ⟨w, rfl⟩))
      ⟨1, doing_nothing_is_a_process, onArm₁, by simp, by simp⟩
      ⟨1, doing_nothing_is_a_process, onArm₂, by simp, by simp⟩
      the_two_arms_are_the_whole
      the_common_knock_is_undone_by_its_adjoint.1 the_common_knock_is_undone_by_its_adjoint.2
      (by
        rintro ω ⟨w, rfl⟩ e ⟨p, hp, g, hg, rfl⟩
        have hk := where_the_count_is_the_weight_the_reading_of_an_effect_is_the_count_after_its_process
          S hW p (knockBoth *ᵥ w)
        have h0 := where_the_count_is_the_weight_the_reading_of_an_effect_is_the_count_after_its_process
          S hW p w
        have hU := no_count_after_a_process_sees_the_common_knock p hp w
        show S (1, 0) * (w ⬝ᵥ (star knockBoth * (star p * g * p) * knockBoth) *ᵥ w) =
          S (1, 0) * (w ⬝ᵥ (star p * g * p) *ᵥ w)
        rw [the_form_of_a_table_after_a_process_is_its_form_on_what_the_process_leaves knockBoth]
        rcases hg with rfl | rfl | rfl
        · rw [hk.1, h0.1]
          exact hU.1
        · rw [hk.2.1, h0.2.1]
          exact hU.2.1
        · rw [hk.2.2, h0.2.2]
          exact hU.2.2)
  exact ⟨hW, hcentral.1, hcentral.2, the_common_knock_done_twice_is_minus_the_unit⟩

end APFSib.ChainJoined
