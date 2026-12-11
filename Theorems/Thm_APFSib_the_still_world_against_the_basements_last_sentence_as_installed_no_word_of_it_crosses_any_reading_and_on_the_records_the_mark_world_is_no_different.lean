/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-01; not gated, not reviewed)
name: APFSib_the_still_world_against_the_basements_last_sentence_as_installed_no_word_of_it_crosses_any_reading_and_on_the_records_the_mark_world_is_no_different
title: The still world against the basement's last sentence as installed. No word of the still world crosses any
 reading of its state, and on the records the mark world is no different
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 21:02 Pacific: "proceed", to this seat's line "Next I run the still world against
 the basement's last sentence". FOUNDATION_INPUTS at 2026-11-28.1 (sha256 4ef69950...), block basement_20261126,
 read again on the author's computer this evening, after 21:03. The last sentence of its wording is the scoped form of R2 (call 52):
 "Where the occupant keeps no record of a mark drawn round its own cell, that mark's re-entry crosses it, and keeps
 no record of any distinction the occupant does record." Its field last_sentence adds: "Still open: whether the
 held distinctions of the grid are forms of the mark." The basement's typed terms of 2026-11-26, which that block
 names as its formal reference (APFSib.Basement: ReEnters, CrossesAt). The builder's still world of 2026-11-28 and
 his theorem that no word of it moves any raw state. The mark world of Paper 6 (APFPaper6.MarkWorld).
status: PROVED, from the files named. The basement's sentence is NOT typed here as a form of an input, and no form
 of it is proposed. What is typed is what a crossing step is, in the basement's own terms, and what the two
 SUPPLIED worlds have of one.
statement: in words.
 1. (a_step_that_crosses_a_distinction_moves_every_state) A step that crosses a distinction moves every state.
 2. (a_step_that_moves_no_state_crosses_no_distinction) So a step that moves no state crosses none.
 3. (along_a_step_that_crosses_it_a_distinction_reads_as_a_mark_that_re_enters) Along a step that crosses it, a
    distinction reads as a mark that re-enters.
 4. (the_basements_own_re_entry_crosses_its_one_distinction, the_basements_own_re_entry_moves_each_of_its_two_states)
    The basement's own context: its re-entry crosses its one distinction, and moves each of its two states.
 5. (in_the_still_world_no_word_turns_over_any_reading_of_the_state) In the still world no word turns over any
    two-valued reading of the raw state, of the records or of the number.
 6. (in_the_still_world_a_step_that_crosses_a_reading_is_carried_out_by_no_word_at_any_state) So a step that crosses
    any reading is carried out by no word of the still world, at any state.
 7. (in_the_mark_world_no_fragment_undraws_a_record, in_the_mark_world_no_word_undraws_a_record) In the mark
    world no fragment, and so no word, takes a record that is drawn to one that is not.
 8. (in_the_mark_world_a_step_that_crosses_a_record_is_carried_out_by_no_word_where_that_record_is_drawn) So a
    step that crosses the reading of a record is carried out by no word of the mark world at a state where that
    record is drawn.
 9. (in_the_mark_world_the_turn_to_the_next_axis_moves_a_state_and_changes_no_record) Yet the mark world moves: the
    turn to the next axis runs from a state to a different one, and every record reads as before.
note: Whether either world has "a mark drawn round its own cell" that an occupant leaves unrecorded is not typed
 and is not settled here; for the grid the inputs file leaves it open, in the words quoted above. Nothing here
 derives motion from the six inputs or from the basement. No lane. No claim that the transfer is forced, that the
 carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_HeldOnADistinctionRelativeToTheOccupantsRecords
import Definitions.Def_APFPaper6_MarkAndMaking
import Theorems.Thm_APFOne_the_still_world_meets_the_proposed_form_of_the_reduced_B06_on_words

set_option autoImplicit false

namespace APFSib.StillBasementThm

section TheBasementsTerms

open LawsOfForm APFSib.Basement

/-- The crossing, read by the basement's own value, turns a value over. -/
theorem the_crossing_read_by_the_basements_value_turns_a_value_over (b : Bool) :
    value (Form.cross (normal b)) = !b := by
  cases b <;> rfl

/-- **A step that crosses a distinction moves every state.** -/
theorem a_step_that_crosses_a_distinction_moves_every_state {X D : Type*} (reads : D → X → Bool)
    (reenter : X → X) (d : D) (hc : CrossesAt reads reenter d) (x : X) : reenter x ≠ x := by
  intro e
  have h := hc x
  rw [e] at h
  cases hb : reads d x
  · rw [hb] at h
    exact Bool.noConfusion h
  · rw [hb] at h
    exact Bool.noConfusion h

/-- **A step that moves no state crosses no distinction.** -/
theorem a_step_that_moves_no_state_crosses_no_distinction {X D : Type*} [Nonempty X] (reads : D → X → Bool)
    (reenter : X → X) (d : D) (hid : ∀ x, reenter x = x) : ¬ CrossesAt reads reenter d := by
  intro hc
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact a_step_that_crosses_a_distinction_moves_every_state reads reenter d hc x (hid x)

/-- **Along a step that crosses it, a distinction reads as a mark that re-enters.** -/
theorem along_a_step_that_crosses_it_a_distinction_reads_as_a_mark_that_re_enters {X D : Type*}
    (reads : D → X → Bool) (reenter : X → X) (d : D) (hc : CrossesAt reads reenter d) (x : X) :
    ReEnters (fun t => reads d (reenter^[t] x)) := by
  intro t
  show reads d (reenter^[t + 1] x) = value (Form.cross (normal (reads d (reenter^[t] x))))
  rw [Function.iterate_succ_apply', hc, the_crossing_read_by_the_basements_value_turns_a_value_over]

/-- **The basement's own re-entry crosses its one distinction.** -/
theorem the_basements_own_re_entry_crosses_its_one_distinction :
    CrossesAt basementReads basementReenter () := by
  intro b
  show value (Form.cross (normal b)) = !b
  exact the_crossing_read_by_the_basements_value_turns_a_value_over b

/-- **The basement's own re-entry moves each of its two states.** -/
theorem the_basements_own_re_entry_moves_each_of_its_two_states (b : Bool) : basementReenter b ≠ b :=
  a_step_that_crosses_a_distinction_moves_every_state basementReads basementReenter ()
    the_basements_own_re_entry_crosses_its_one_distinction b

end TheBasementsTerms

section TheStillWorld

open APFPaper1.Continuation APFSib.Basement APFOne.StillWorld

/-- **In the still world no word turns over any reading of the raw state.** -/
theorem in_the_still_world_no_word_turns_over_any_reading_of_the_state (r : St → Bool) {g h : Fin 3}
    (W : Word Fr g h) (x y : St) (hex : Executes step W x y) : r y = r x := by
  rw [no_word_moves_any_raw_state W x y hex]

/-- **In the still world a step that crosses a reading is carried out by no word, at any state.** -/
theorem in_the_still_world_a_step_that_crosses_a_reading_is_carried_out_by_no_word_at_any_state {D : Type*}
    (reads : D → St → Bool) (reenter : St → St) (d : D) (hc : CrossesAt reads reenter d) {g h : Fin 3}
    (W : Word Fr g h) (x : St) : ¬ Executes step W x (reenter x) := by
  intro hex
  exact a_step_that_crosses_a_distinction_moves_every_state reads reenter d hc x
    (no_word_moves_any_raw_state W x (reenter x) hex)

end TheStillWorld

section TheMarkWorld

open APFPaper1.Continuation APFSib.Basement APFPaper6.TurnRule3 APFPaper6.MarkWorld

/-- In the mark world no fragment undraws a record. -/
theorem in_the_mark_world_no_fragment_undraws_a_record {g h : Fin 3} (f : Fr g h) (x : St) (rc : Rc)
    (hrc : x.1 rc = true) : (act f x).1 rc = true := by
  cases f with
  | rd s => exact hrc
  | mk s =>
      show Function.update x.1 _ true rc = true
      rw [Function.update_apply]
      split_ifs
      · rfl
      · exact hrc
  | cross => exact hrc

/-- **In the mark world no word undraws a record.** -/
theorem in_the_mark_world_no_word_undraws_a_record {g h : Fin 3} (W : Word Fr g h) :
    ∀ x y : St, Executes step W x y → ∀ rc : Rc, x.1 rc = true → y.1 rc = true := by
  induction W with
  | nil g =>
      intro x y hex rc hrc
      have e : x = y := hex
      rw [← e]
      exact hrc
  | cons f w ih =>
      intro x y hex rc hrc
      obtain ⟨y1, hy1, hrest⟩ := hex
      have e1 : y1 = act f x := hy1.2
      refine ih y1 y hrest rc ?_
      rw [e1]
      exact in_the_mark_world_no_fragment_undraws_a_record f x rc hrc

/-- **In the mark world a step that crosses a record is carried out by no word where that record is drawn.** -/
theorem in_the_mark_world_a_step_that_crosses_a_record_is_carried_out_by_no_word_where_that_record_is_drawn
    (reenter : St → St) (rc : Rc) (hc : CrossesAt (fun (c : Rc) (x : St) => x.1 c) reenter rc) {g h : Fin 3}
    (W : Word Fr g h) (x : St) (hx : x.1 rc = true) : ¬ Executes step W x (reenter x) := by
  intro hex
  have h1 := in_the_mark_world_no_word_undraws_a_record W x (reenter x) hex rc hx
  have h2 : (reenter x).1 rc = !x.1 rc := hc x
  rw [h1, hx] at h2
  exact Bool.noConfusion h2

/-- **Yet the mark world moves: the turn to the next axis moves a state and changes no record.** -/
theorem in_the_mark_world_the_turn_to_the_next_axis_moves_a_state_and_changes_no_record (g : Fin 3) :
    ∃ x y : St, Executes step (turnNext g).2 x y ∧ y ≠ x ∧ y.1 = x.1 := by
  refine ⟨(fun _ => false, ⟨1, 0, 0, 0⟩), (fun _ => false, relay ⟨1, 0, 0, 0⟩), ?_, ?_, rfl⟩
  · exact ⟨(fun _ => false, relay ⟨1, 0, 0, 0⟩), ⟨trivial, rfl⟩, rfl⟩
  · intro e
    have h2 : (relay ⟨1, 0, 0, 0⟩ : Num4) = ⟨1, 0, 0, 0⟩ := congrArg Prod.snd e
    have h3 := congrArg Num4.y h2
    simp [relay] at h3

end TheMarkWorld

end APFSib.StillBasementThm
