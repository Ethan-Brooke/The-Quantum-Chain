/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFMark_the_wave_in_marks_meets_the_ruled_reading_with_two_crossings_as_the_change_the_perturbation_cannot_see_and_what_two_ways_of_counting_give
title: The wave put into the arithmetic of marks: the keeper puts back up to two crossings, which no value sees; holding takes a mark exactly when some perturbation turns the side over; counted as drawn each turn is a mark; counted as the records of the two sides, any number of turns is two records
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-25, 20:19 Pacific time ("Proceed"). His ruling of 19:39 Pacific,
 as this seat's record has it, typed as PutsBackUpToUnseen (pass 189). The second note of session
 EthanBrooke-01WrrBvt of 2026-11-25, whose statement F, proved there by hand, is typed here.
 Def_APFMark_TheWaveInMarksAndRunsOfSteps. The theorem files of passes 189 and 191 and this seat's file
 of 2026-11-20 on the mark world. FOUNDATION_INPUTS is not consumed anew: no declared form is used.
consumes_inputs: none anew.
named_hypotheses: none. Parts 1 and 4 are of supplied worlds. Parts 2 and 3 are of the arithmetic.
statement: Part 1, the world MarkWave. (the_wave_in_marks_meets_what_pass_184_asks)
 (two_crossings_are_a_change_the_perturbation_cannot_see)
 (in_the_wave_in_marks_the_keeper_puts_back_up_to_two_crossings)
 (two_crossings_draw_two_marks_and_change_no_value) and are not no change.
 (two_crossings_of_a_simple_expression_simplify_to_it)
 (the_wave_in_marks_runs_and_each_return_leaves_two_more_marks)
 (the_wave_in_marks_runs_without_end_under_the_ruled_reading).
 Part 2. (every_response_that_holds_the_side_has_a_mark_exactly_when_some_perturbation_turns_it_over)
 for a class of perturbations and a set of held arrangements: every one step that brings the value
 back after each of them has a mark, exactly when some one of them changes the value of some held
 arrangement.
 Part 3. (a_run_whose_every_step_changes_the_value_draws_a_mark_at_each_step)
 (under_a_bound_on_the_marks_drawn_a_side_is_turned_over_only_so_many_times).
 Part 4, the mark world of 2026-11-20.
 (a_reading_word_that_visits_both_sides_keeps_two_records_whatever_its_length) and is billed two.
reading: the two ways of counting part exactly here. Counted as drawn, a wave of k turns is k marks.
 Counted as that world counts, a record for each side and a record kept again counted once, it is two
 records for every k. Which of them the bill of the inputs is, is the author's to say.
not_claimed: that a mark drawn is a record kept; that a mark drawn and cancelled is or is not a record
 kept; that a bound on the marks drawn is what B04 says; that the world MarkWave is a world of the inputs;
 that a perturbation is a process of the context; that the wave is derived from the declared forms;
 time as a primitive.
-/
import Definitions.Def_APFMark_TheWaveInMarksAndRunsOfSteps
import Theorems.Thm_APFPaper5_K1_put_back_up_to_a_change_the_perturbations_cannot_see_gives_the_wave_without_end_and_with_the_ring_in_the_state_the_change_is_both_outputs_turned_over
import Theorems.Thm_APFPaper6_the_mark_world_of_2026_11_20_has_a_protocol_for_each_arrangement_of_marks_billed_as_the_marks_left_when_it_is_simplified

set_option autoImplicit false
namespace APFMark
open LawsOfForm APFPaper1.Enforce

/-! ## Part 1. The wave in marks -/

theorem the_wave_in_marks_meets_what_pass_184_asks :
    (∀ q, MaintainsAgainst MarkWave.pert (fun _ => True) value (MarkWave.after q) →
        MarkWave.drawsAMark q) ∧
      (¬ MarkWave.drawsAMark false) ∧
      (∀ (t : Form → Form) (x : Form), value (MarkWave.after false t x) = value (t x)) := by
  refine ⟨?_, fun h => Bool.noConfusion h, fun _ _ => rfl⟩
  intro q hq
  cases q with
  | true => rfl
  | false =>
    have h : value (MarkWave.after false Form.cross Form.blank) = value Form.blank :=
      hq Form.cross rfl Form.blank trivial
    have h' : (true : Bool) = false := h
    exact Bool.noConfusion h'

theorem two_crossings_are_a_change_the_perturbation_cannot_see :
    UnseenByPerturbations MarkWave.pert (fun _ => True) value MarkWave.twice := by
  refine ⟨fun x => ?_, fun _ _ => trivial, ?_⟩
  · show (!(!(value x))) = value x
    exact Bool.not_not _
  · intro t ht x
    have e : t = Form.cross := ht
    subst e
    rfl

theorem in_the_wave_in_marks_the_keeper_puts_back_up_to_two_crossings :
    PutsBackUpToUnseen MarkWave.pert (fun _ => True) value MarkWave.after true := by
  intro t ht x _
  have e : t = Form.cross := ht
  subst e
  exact ⟨MarkWave.twice, two_crossings_are_a_change_the_perturbation_cannot_see, rfl⟩

theorem two_crossings_draw_two_marks_and_change_no_value (x : Form) :
    marksDrawn (MarkWave.twice x) = marksDrawn x + 2 ∧ value (MarkWave.twice x) = value x ∧
      MarkWave.twice x ≠ x := by
  have h2 : marksDrawn (MarkWave.twice x) = marksDrawn x + 2 := rfl
  refine ⟨h2, ?_, fun h => ?_⟩
  · show (!(!(value x))) = value x
    exact Bool.not_not _
  · have h1 : marksDrawn (MarkWave.twice x) = marksDrawn x := by rw [h]
    omega

theorem two_crossings_of_a_simple_expression_simplify_to_it (v : Bool) :
    Simplifies (MarkWave.twice (normal v)) (normal v) := by
  cases v
  · exact Simplifies.order
  · exact Simplifies.cross Simplifies.order

theorem the_wave_in_marks_runs_and_each_return_leaves_two_more_marks (x : Form) (j : Nat) :
    value (MarkWave.twice^[j] x) = value x ∧
      value (Form.cross (MarkWave.twice^[j] x)) = !(value x) ∧
      marksDrawn (MarkWave.twice^[j] x) = marksDrawn x + 2 * j := by
  induction j with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨h1, _, h3⟩ := ih
    have a1 := (two_crossings_draw_two_marks_and_change_no_value (MarkWave.twice^[j] x)).1
    have a2 := (two_crossings_draw_two_marks_and_change_no_value (MarkWave.twice^[j] x)).2.1
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_, ?_⟩
    · rw [a2, h1]
    · show (!(value (MarkWave.twice (MarkWave.twice^[j] x)))) = !(value x)
      rw [a2, h1]
    · rw [a1, h3]
      omega

theorem the_wave_in_marks_runs_without_end_under_the_ruled_reading :
    ∃ t ∈ MarkWave.pert, ∃ x : Form, ∃ e : Nat → Form, e 0 = x ∧
      ∀ j, e (j + 1) = MarkWave.after true t (e j) ∧
        value (e j) = oscillator (value x) (2 * j) ∧
        value (t (e j)) = oscillator (value x) (2 * j + 1) := by
  obtain ⟨h1, h2, h3⟩ := the_wave_in_marks_meets_what_pass_184_asks
  obtain ⟨t, ht, x, _, e, e0, he⟩ :=
    APFPaper5.K1.put_back_up_to_a_change_the_perturbations_cannot_see_gives_the_wave_without_end
      MarkWave.pert (fun _ => True) value MarkWave.after MarkWave.drawsAMark h1 false h2 h3 true
      in_the_wave_in_marks_the_keeper_puts_back_up_to_two_crossings
  exact ⟨t, ht, x, e, e0, fun j => ⟨(he j).2.1, (he j).2.2.2.1, (he j).2.2.2.2⟩⟩

/-! ## Part 2. Holding takes a mark exactly when something turns the side over -/

theorem every_response_that_holds_the_side_has_a_mark_exactly_when_some_perturbation_turns_it_over
    (T : Set Hole) (H : Set Form) :
    (∀ k : Hole, (∀ t ∈ T, ∀ a ∈ H, value (fill k (fill t a)) = value a) → 1 ≤ holeMarks k) ↔
      ∃ t ∈ T, ∃ a ∈ H, value (fill t a) ≠ value a := by
  constructor
  · intro h
    by_contra hno
    have hall : ∀ t ∈ T, ∀ a ∈ H, value (fill Hole.here (fill t a)) = value a := by
      intro t ht a ha
      by_contra hne
      exact hno ⟨t, ht, a, ha, hne⟩
    have h1 := h Hole.here hall
    have h2 : (1 : Nat) ≤ 0 := h1
    omega
  · rintro ⟨t, ht, a, ha, hne⟩ k hk
    exact (what_brings_a_side_back_after_it_is_turned_over_has_a_mark t k a hne (hk t ht a ha)).2

/-! ## Part 3. Counted as drawn, each turn is a mark -/

theorem a_run_whose_every_step_changes_the_value_draws_a_mark_at_each_step (cs : List Hole) :
    ∀ a : Form, EveryStepChangesTheValue a cs →
      marksDrawn a + cs.length ≤ marksDrawn (runOf a cs) := by
  induction cs with
  | nil =>
    intro a _
    exact Nat.le_refl _
  | cons c cs ih =>
    intro a h
    obtain ⟨h1, h2⟩ := h
    have m := a_hole_that_changes_a_value_has_a_mark c a h1
    have e := the_marks_of_a_filled_hole c a
    have i := ih (fill c a) h2
    show marksDrawn a + (cs.length + 1) ≤ marksDrawn (runOf (fill c a) cs)
    omega

theorem under_a_bound_on_the_marks_drawn_a_side_is_turned_over_only_so_many_times
    (cs : List Hole) (a : Form) (bound : Nat) (h : EveryStepChangesTheValue a cs)
    (hb : marksDrawn (runOf a cs) ≤ bound) : cs.length ≤ bound := by
  have h1 := a_run_whose_every_step_changes_the_value_draws_a_mark_at_each_step cs a h
  omega

end APFMark

/-! ## Part 4. Counted as the mark world of 2026-11-20 counts -/

namespace APFPaper6.MarkWorld
open APFPaper1.Continuation APFPaper6.TurnRule3

theorem a_reading_word_that_visits_both_sides_keeps_two_records_whatever_its_length (g : Fin 3)
    (l : List Bool) (ht : true ∈ l) (hf : false ∈ l) :
    (keptP g (pOf g l)).card = 2 ∧
      ((calibration g (wholeRes g (pOf g l)) : NNReal) : ℝ) = 2 := by
  have e : l.toFinset = {true, false} := by
    ext b
    cases b <;> simp [ht, hf]
  have c : (keptP g (pOf g l)).card = 2 := by
    rw [what_a_reading_protocol_keeps, e]
    simp
  refine ⟨c, ?_⟩
  rw [the_bill_is_the_number_of_records_kept, c]
  norm_num

end APFPaper6.MarkWorld
