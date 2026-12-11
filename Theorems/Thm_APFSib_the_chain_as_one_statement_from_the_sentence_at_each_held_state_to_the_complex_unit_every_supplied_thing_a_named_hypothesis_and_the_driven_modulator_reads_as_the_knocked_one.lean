/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_chain_as_one_statement_from_the_sentence_at_each_held_state_to_the_complex_unit_every_supplied_thing_a_named_hypothesis_and_the_driven_modulator_reads_as_the_knocked_one
title: The chain from the attaching sentence to the complex unit as one Lean statement. Every supplied thing is
 a named hypothesis, so the hypothesis list of the last theorem is the list of what is left
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The files imported below, and the author's word named in the page of 2026-12-03 that
 carries this file.
status: PROVED as stated, each theorem on the hypotheses it names. Built at this seat with no message. Nothing
 is derived from the inputs.
statement: in words. The join that was cited and not typed at 12:34 today is typed here: the modulator driven by
 a held distinction reads, after each change of the side, as the modulator knocked that many times in its
 context. It rests on the builder's theorems of 26 November on a knock in the modulator's context. How the one
 statement is built. It has three parts that meet at one modulator. (run) From the sentence, the distinction is
 knocked over and brought back without end, and the two outputs of its modulator after k changes are those of
 the modulator knocked k times. (arms) Read as signs, as the number of a place, and part for part as two arms, a
 knock of that modulator and of a second one is the common knock, and a knock of it alone is the knock of the
 first arm. (end) Under the seven hypotheses on the count, the count is the weight and the common knock is a
 central square root of minus one of the algebra the counts generate. The parts are joined by the modulator and
 its knocks. The second modulator is any settled one: that two held distinctions sit in one context is supplied.
 What is in the types and not in the hypothesis list: that a count is a function of the two-part number an arm
 holds; that what the arms hold are real numbers that add; the reading of the two outputs as signs; the reading
 of a number part for part.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_where_at_each_held_state_some_step_would_turn_a_distinction_that_a_protocol_maintains_it_is_knocked_over_and_brought_back_without_end_and_turns_the_modulator_a_quarter_each_time
import Theorems.Thm_APFSib_two_modulators_read_as_the_two_arms_a_knock_of_both_is_the_common_knock_a_knock_of_one_is_the_knock_of_one_arm_and_under_the_seven_hypotheses_a_knock_of_both_is_the_complex_unit

set_option autoImplicit false

namespace APFSib.ChainWhole

open Matrix LawsOfForm APFPaper1.Enforce APFPaper5.K1 APFMark.Inside
open APFSib.Enforceable APFSib.ChainJoined APFSib.NumberAsArms APFSib.ModulatorsAsArms

/-- The quarter turn of the two outputs: the first becomes the second turned over, and the second becomes
the first. -/
theorem the_quarter_turn_of_the_two_outputs_makes_the_first_the_second_turned_over_and_the_second_the_first
    (t : Fin 8 → Bool) :
    quarterOn (3 : Fin 8) 7 t 3 = !(t 7) ∧ quarterOn (3 : Fin 8) 7 t 7 = t 3 := by
  constructor <;> simp [quarterOn, holdStep, rename, rearrange]

/-- With the ring settled, any number of knocks in the modulator's context leave it settled and are that
many quarter turns of the two outputs. -/
theorem with_the_ring_settled_knocks_in_the_context_are_that_many_quarter_turns_of_the_two_outputs
    (k : Nat) (z : APFMark.Wired.St modulator)
    (hz : APFPaper5.K1.SideAndRing.held (readsCell z)) :
    APFPaper5.K1.SideAndRing.held (readsCell ((knockIn cellIn)^[k] z)) ∧
    (readsCell ((knockIn cellIn)^[k] z)).2 3 = ((quarterOn (3 : Fin 8) 7)^[k] (readsCell z).2) 3 ∧
    (readsCell ((knockIn cellIn)^[k] z)).2 7 = ((quarterOn (3 : Fin 8) 7)^[k] (readsCell z).2) 7 := by
  induction k with
  | zero => exact ⟨hz, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h0, h3, h7⟩ := ih
    obtain ⟨g0, g3, g7⟩ :=
      with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs ((knockIn cellIn)^[k] z) h0
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨q3, q7⟩ :=
      the_quarter_turn_of_the_two_outputs_makes_the_first_the_second_turned_over_and_the_second_the_first
        ((quarterOn (3 : Fin 8) 7)^[k] (readsCell z).2)
    exact ⟨g0, by rw [g3, q3, h7], by rw [g7, q7, h3]⟩

/-- The join. The modulator driven by a held distinction reads, after each change of the side, as the
modulator knocked that many times in its context. -/
theorem the_modulator_driven_by_a_held_distinction_reads_after_each_change_as_the_modulator_knocked_that_many_times
    {X : Type*} (steps : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (answer : (X → X) → X → X)
    (the_sentence : AtEachHeldStateSomeStepWouldTurn steps held d)
    (the_protocol_maintains_it : MaintainsAgainst steps held d answer)
    (what_is_held_stays_held : ∀ t ∈ steps, ∀ x, held x → held (answer t x))
    (x0 : X) (something_is_held : held x0)
    (z : APFMark.Wired.St modulator)
    (the_modulator_is_settled : APFPaper5.K1.SideAndRing.held (readsCell z))
    (the_modulator_reads_the_side : (readsCell z).1 = d x0)
    (hold : Nat) (each_input_is_held_four_steps_or_more : 4 ≤ hold) :
    ∃ (e : Nat → X) (τ : Nat → X → X) (a : Nat → Bool), e 0 = x0 ∧
      (∀ j, τ j ∈ steps ∧ e (j + 1) = answer (τ j) (e j) ∧ a (2 * j) = d (τ j (e j)) ∧
        a (2 * j + 1) = d (e (j + 1))) ∧
      ∀ k, drivenTrace eightStep hold a (readsCell z).2 k 3 =
            (readsCell ((knockIn cellIn)^[k] z)).2 3 ∧
          drivenTrace eightStep hold a (readsCell z).2 k 7 =
            (readsCell ((knockIn cellIn)^[k] z)).2 7 := by
  have hs : eightStep (d x0) (readsCell z).2 = (readsCell z).2 := by
    rw [← the_modulator_reads_the_side]
    exact the_modulator_is_settled
  obtain ⟨e, τ, a, he, hrun, hk⟩ :=
    where_at_each_held_state_some_step_would_turn_a_distinction_that_a_protocol_maintains_the_modulator_turns_a_quarter_each_time
      steps held d answer the_sentence the_protocol_maintains_it what_is_held_stays_held x0
      something_is_held hold each_input_is_held_four_steps_or_more (readsCell z).2 hs
  refine ⟨e, τ, a, he, hrun, fun k => ?_⟩
  obtain ⟨-, r3, r7⟩ :=
    with_the_ring_settled_knocks_in_the_context_are_that_many_quarter_turns_of_the_two_outputs k z
      the_modulator_is_settled
  exact ⟨by rw [(hk k).1, r3], by rw [(hk k).2, r7]⟩

/-- **The chain as one statement.** From the sentence at each held state to the complex unit. -/
theorem the_chain_from_the_sentence_at_each_held_state_to_the_complex_unit
    {X : Type*} (steps : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (answer : (X → X) → X → X)
    (the_sentence : AtEachHeldStateSomeStepWouldTurn steps held d)
    (the_protocol_maintains_it : MaintainsAgainst steps held d answer)
    (what_is_held_stays_held : ∀ t ∈ steps, ∀ x, held x → held (answer t x))
    (x0 : X) (something_is_held : held x0)
    (z : APFMark.Wired.St modulator)
    (the_modulator_is_settled : APFPaper5.K1.SideAndRing.held (readsCell z))
    (the_modulator_reads_the_side : (readsCell z).1 = d x0)
    (hold : Nat) (each_input_is_held_four_steps_or_more : 4 ≤ hold)
    (S : ℝ × ℝ → ℝ) (P : Set Proc)
    (pairs_only : ∀ a b c : ℝ × ℝ,
      S (a + b + c) + S a + S b + S c = S (a + b) + S (a + c) + S (b + c))
    (not_below_nought : ∀ w, 0 ≤ S w)
    (scaling_down_scores_no_more : ∀ (t : ℝ) (w : ℝ × ℝ), 0 ≤ t → t ≤ 1 → S (t • w) ≤ S w)
    (the_unit_scores_something : S (1, 0) ≠ 0)
    (doing_nothing_is_a_process : (1 : Proc) ∈ P)
    (no_count_after_a_process_sees_the_common_knock : NoCountSeesTheCommonKnock S P)
    (the_knock_of_the_second_arm_is_a_process : onArm₁ + knockBoth * onArm₂ ∈ P) :
    (∃ (e : Nat → X) (τ : Nat → X → X) (a : Nat → Bool), e 0 = x0 ∧
      (∀ j, τ j ∈ steps ∧ e (j + 1) = answer (τ j) (e j) ∧ a (2 * j) = d (τ j (e j)) ∧
        a (2 * j + 1) = d (e (j + 1))) ∧
      ∀ k, drivenTrace eightStep hold a (readsCell z).2 k 3 =
            (readsCell ((knockIn cellIn)^[k] z)).2 3 ∧
          drivenTrace eightStep hold a (readsCell z).2 k 7 =
            (readsCell ((knockIn cellIn)^[k] z)).2 7) ∧
    (∀ z2 : APFMark.Wired.St modulator, APFPaper5.K1.SideAndRing.held (readsCell z2) →
      armsPlain (numOfTwo (knockIn cellIn z) (knockIn cellIn z2)) =
          knockBoth *ᵥ armsPlain (numOfTwo z z2) ∧
        armsPlain (numOfTwo (knockIn cellIn z) z2) =
          (knockBoth * onArm₁ + onArm₂) *ᵥ armsPlain (numOfTwo z z2)) ∧
    (∀ a b : ℝ, S (a, b) = S (1, 0) * (a * a + b * b)) ∧
    knockBoth ∈ StarAlgebra.adjoin ℝ (effects P) ∧
    (∀ b ∈ StarAlgebra.adjoin ℝ (effects P), knockBoth * b = b * knockBoth) ∧
    knockBoth * knockBoth = -1 := by
  obtain ⟨hW, hk, hC, hsq⟩ :=
    the_chain_joined_where_the_knock_of_the_second_arm_is_a_process_the_counts_alone_generate_a_central_square_root_of_minus_one
      S P pairs_only not_below_nought scaling_down_scores_no_more the_unit_scores_something
      doing_nothing_is_a_process no_count_after_a_process_sees_the_common_knock
      the_knock_of_the_second_arm_is_a_process
  refine ⟨?_, ?_, hW, hk, hC, hsq⟩
  · exact
      the_modulator_driven_by_a_held_distinction_reads_after_each_change_as_the_modulator_knocked_that_many_times
        steps held d answer the_sentence the_protocol_maintains_it what_is_held_stays_held x0
        something_is_held z the_modulator_is_settled the_modulator_reads_the_side hold
        each_input_is_held_four_steps_or_more
  · intro z2 h2
    exact ⟨with_the_rings_settled_a_knock_of_both_modulators_is_the_common_knock_of_the_two_arms z z2
        the_modulator_is_settled h2,
      (with_the_ring_settled_a_knock_of_one_modulator_alone_is_the_knock_of_one_arm z z2).1
        the_modulator_is_settled⟩

end APFSib.ChainWhole
