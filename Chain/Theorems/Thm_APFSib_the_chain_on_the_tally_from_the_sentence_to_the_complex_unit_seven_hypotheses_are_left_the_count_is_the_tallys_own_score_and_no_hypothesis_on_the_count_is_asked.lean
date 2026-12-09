/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_the_chain_on_the_tally_from_the_sentence_to_the_complex_unit_seven_hypotheses_are_left_the_count_is_the_tallys_own_score_and_no_hypothesis_on_the_count_is_asked
title: A correction to this seat's one statement of 12:41 today, and the chain typed again on what was already
 on file
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The files imported below, and the author's word named in the page of 2026-12-03 that
 carries this file.
status: PROVED as stated, each theorem on the hypotheses it names. Built at this seat with no message. Nothing
 is derived from the inputs.
statement: in words. The statement of 12:41 asked seven hypotheses of the count and left the sum and the
 transfer in its types. This seat's own tally files of 1 and 2 December had already made most of them theorems:
 a place holds a tally of unit ways, each a modulator's two outputs on a heading; the number of a tally is the
 sum over its ways; the score of two tallies is K1's overlap summed over pairs. Then, as theorems there: the
 number is all that the score can tell of a tally; a knock of every way keeps the score; a way tallied with its
 opposite has number nought; and the score of a tally with itself is the weight of its number. So here the count
 is the tally's own score and no hypothesis is asked of it. (run) As at 12:41: from the sentence, the
 distinction is knocked over and brought back without end, and its modulator reads after k changes as the
 modulator knocked k times. (tally) That modulator and a second one are the tally of one way on each heading.
 The count of the weight over the two arms of its number is the tally's score with itself. A knock of both is
 the common knock, and so is a knock of every way of any tally. (end) The common knock is a central square root
 of minus one of the algebra that the counts after the operations on a way generate. No hypothesis: the instance
 of 11:55 today. Seven hypotheses are left, all on the run: the sentence, the maintaining protocol, what is held
 stays held, something is held, the modulator reads the side, it is settled, each input is held four steps or
 more. What is in the definitions and not in that list: that a place holds a tally of unit ways scored by K1's
 overlap over pairs; that the processes are the operations on a way; the reading of two outputs as signs; the
 reading of a number part for part. The first is the author's ruling of 19 and 20 November. None is derived from
 the six inputs here.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_the_chain_as_one_statement_from_the_sentence_at_each_held_state_to_the_complex_unit_every_supplied_thing_a_named_hypothesis_and_the_driven_modulator_reads_as_the_knocked_one
import Theorems.Thm_APFSib_the_score_of_two_tallies_of_unit_ways_summed_over_pairs_is_the_product_of_their_numbers_part_by_part_with_itself_it_is_the_weight_and_the_number_is_all_that_the_score_can_tell

set_option autoImplicit false

namespace APFSib.ChainOnTheTally

open Matrix LawsOfForm APFPaper1.Enforce APFPaper5.K1 APFMark.Inside APFPaper6.TurnRule3
open APFSib.Enforceable APFSib.ChainJoined APFSib.NumberAsArms APFSib.ModulatorsAsArms APFSib.ChainWhole
open APFSib.UnitWays APFSib.TallyThm APFSib.Links

/-- Read part for part, the count of the weight over the two arms of a tally's number is the tally's score
with itself. -/
theorem read_part_for_part_the_count_of_the_weight_over_the_two_arms_of_a_tallys_number_is_the_tallys_score_with_itself
    (n : Tally) :
    totalCount (fun w : ℝ × ℝ => w.1 * w.1 + w.2 * w.2) (armsPlain (numT n)) =
      ((scoreT n n : ℤ) : ℝ) := by
  rw [the_score_of_a_tally_with_itself_is_the_weight_of_its_number]
  exact
    (read_part_for_part_the_weight_of_a_number_is_the_total_count_of_the_weight_over_the_two_arms
      (numT n)).symm

/-- Read part for part, a knock of every way of a tally is the common knock of the two arms. -/
theorem read_part_for_part_a_knock_of_every_way_of_a_tally_is_the_common_knock (n : Tally) :
    armsPlain (numT (knockT n)) = knockBoth *ᵥ armsPlain (numT n) := by
  rw [the_number_of_a_tally_with_every_way_knocked_is_the_number_turned]
  exact
    (read_part_for_part_the_common_quarter_turn_and_the_turn_in_place_by_the_grids_unit_are_the_common_knock
      (numT n)).2

/-- **The chain on the tally.** From the sentence at each held state to the complex unit, with no
hypothesis asked of the count. -/
theorem the_chain_on_the_tally_from_the_sentence_at_each_held_state_to_the_complex_unit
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
    (∃ (e : Nat → X) (τ : Nat → X → X) (a : Nat → Bool), e 0 = x0 ∧
      (∀ j, τ j ∈ steps ∧ e (j + 1) = answer (τ j) (e j) ∧ a (2 * j) = d (τ j (e j)) ∧
        a (2 * j + 1) = d (e (j + 1))) ∧
      ∀ k, drivenTrace eightStep hold a (readsCell z).2 k 3 =
            (readsCell ((knockIn cellIn)^[k] z)).2 3 ∧
          drivenTrace eightStep hold a (readsCell z).2 k 7 =
            (readsCell ((knockIn cellIn)^[k] z)).2 7) ∧
    (∀ z2 : APFMark.Wired.St modulator, APFPaper5.K1.SideAndRing.held (readsCell z2) →
      numOfTwo z z2 = numT (fun v => single (true, (readsCell z).2 3, (readsCell z).2 7) v +
          single (false, (readsCell z2).2 3, (readsCell z2).2 7) v) ∧
        armsPlain (numOfTwo (knockIn cellIn z) (knockIn cellIn z2)) =
          knockBoth *ᵥ armsPlain (numOfTwo z z2)) ∧
    (∀ n : Tally,
      totalCount (fun w : ℝ × ℝ => w.1 * w.1 + w.2 * w.2) (armsPlain (numT n)) =
          ((scoreT n n : ℤ) : ℝ) ∧
        armsPlain (numT (knockT n)) = knockBoth *ᵥ armsPlain (numT n) ∧
        (∀ n' : Tally, scoreT (knockT n) (knockT n') = scoreT n n') ∧
        (∀ n' : Tally, numT n = numT n' ↔ ∀ m, scoreT n m = scoreT n' m)) ∧
    knockBoth ∈ StarAlgebra.adjoin ℝ (effects operationsOnAWay) ∧
    (∀ b ∈ StarAlgebra.adjoin ℝ (effects operationsOnAWay), knockBoth * b = b * knockBoth) ∧
    knockBoth * knockBoth = -1 := by
  obtain ⟨-, hk, hC, hsq⟩ :=
    the_librarys_number_at_a_place_is_an_instance_the_turn_in_place_by_the_grids_unit_is_a_central_square_root_of_minus_one_of_what_the_counts_generate
  refine ⟨?_, ?_, ?_, hk, hC, hsq⟩
  · exact
      the_modulator_driven_by_a_held_distinction_reads_after_each_change_as_the_modulator_knocked_that_many_times
        steps held d answer the_sentence the_protocol_maintains_it what_is_held_stays_held x0
        something_is_held z the_modulator_is_settled the_modulator_reads_the_side hold
        each_input_is_held_four_steps_or_more
  · intro z2 h2
    exact ⟨two_modulators_read_as_a_number_are_the_number_of_the_tally_of_one_way_on_each_heading z z2,
      with_the_rings_settled_a_knock_of_both_modulators_is_the_common_knock_of_the_two_arms z z2
        the_modulator_is_settled h2⟩
  · intro n
    exact ⟨read_part_for_part_the_count_of_the_weight_over_the_two_arms_of_a_tallys_number_is_the_tallys_score_with_itself n,
      read_part_for_part_a_knock_of_every_way_of_a_tally_is_the_common_knock n,
      fun n' => a_knock_of_every_way_keeps_the_score n n',
      fun n' => the_number_is_all_that_the_score_can_tell_of_a_tally n n'⟩

end APFSib.ChainOnTheTally
