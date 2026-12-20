/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_in_the_world_of_marks_in_word_form_the_two_moves_are_wires_that_can_follow_every_state_and_read_at_marks_3_and_7_the_modulator_has_47_causal_states_where_reached_and_149_in_all
title: In the world of marks in word form, the two moves are wires that can follow every state; read at marks 3 and 7
 the modulator has 47 causal states where reached, and 149 in all
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 09:43 ("continue to push at any remaining limits"). The limit: the E4
 machine's two moves (the side turned over alone; one step of the ring) were circuit commands, and Sib 605 said
 no one had shown that B06 allows them. That was read too broadly from MSG 498, which spoke of a replacement
 drawing. On file for E4: in the world of marks in word form, which meets the proposed form of the reduced B06
 (Thm_APFMark_the_world_of_marks_in_word_form_meets_the_proposed_form_of_the_reduced_B06...), every wire can
 follow every state, the feed-back keeps the record of its place and bills one unit, and a step of the ring keeps
 no record. The knock there is the feed-back and four ring steps, read as K1's knock (row of
 Thm_APFMark_Spencer_Browns_modulator_as_wires_of_one_context...).
status: theorems on supplied definitions. Research under record 196; no count change.
statement: in words.
 The machine in general.
 1. (a_map_that_moves_with_the_steps_carries_runs)
 2. (through_a_map_that_moves_with_the_steps_one_future_is_one_future_of_the_images) Where the reading is read
    through the map.
 3. (a_map_onto_that_moves_with_the_steps_and_carries_the_reading_keeps_the_count_of_causal_states)
 E4 in the world of marks in word form.
 4. (each_move_made_by_its_wire_reads_as_the_move) Read at the cell inside the mark and the ring, the feed-back is
    the side turned over and the ring wire is one step: the E4 machine is the modulator's, read.
 5. (a_word_of_moves_made_by_wires_reads_as_the_word_of_moves)
 6. (each_move_can_follow_every_state) and (every_word_of_moves_can_follow_every_state): in the world's own
    sense, B01's "can follow" with the bill no more than the capacity.
 7. (every_side_and_ring_is_read_off_some_state_of_the_modulator)
 8. (the_modulators_reached_states_read_as_exactly_the_reached_states)
 9. Read at marks 3 and 7: 47 causal states where reached, 149 in all; at mark 3: 43 and 135; at all eight
    marks: 118 and 512. Each the same count as on K1's ring.
note: What it shows. The two moves of the E4 machine are processes of a world on file that meets the proposed form
 of the reduced B06, each able to follow every state, with the feed-back billing one unit (the record of its place)
 and a ring step none. The counts of the K1 files hold there unchanged. What it does not show: that the proposed
 form is the counted B06 (it is the proposed form), or that the world must offer the two moves separately; the
 knock is their composite. Cells there hold forms; their values are what is read.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTwoMovesAsWiresOfTheModulatorInWordFormTheStatesTheyReachTheRestsAndEAndTheQuarterTurnRingReadAsChainNumbers
import Theorems.Thm_APFSib_on_K1s_ring_118_states_are_reached_from_the_rests_and_read_at_marks_3_and_7_they_have_47_causal_states_at_mark_3_43_and_at_all_eight_marks_118
import Theorems.Thm_APFSib_on_K1s_ring_of_all_512_states_read_at_marks_3_and_7_there_are_149_causal_states
import Theorems.Thm_APFSib_on_K1s_ring_of_all_512_states_read_at_mark_3_alone_there_are_135_causal_states
import Theorems.Thm_APFMark_in_the_world_of_marks_in_word_form_what_can_follow_is_the_foundations_own_class_a_knock_can_follow_every_state_and_bills_one_record_and_a_word_that_keeps_no_record_changes_no_side
import Theorems.Thm_APFMark_Spencer_Browns_modulator_as_wires_of_one_context_a_knock_is_the_feed_back_and_four_steps_of_the_ring_and_under_a_side_held_by_its_record_the_quarter_turn_runs_on_with_no_side_changed

set_option autoImplicit false

namespace APFSib.Predictor

variable {S A O : Type}

/-- 1. A map that moves with the steps moves with every word. -/
theorem a_map_that_moves_with_the_steps_carries_runs {S' : Type} (step : A → S → S) (step' : A → S' → S')
    (f : S → S') (hf : ∀ a x, f (step a x) = step' a (f x)) (w : List A) (x : S) :
    f (run step w x) = run step' w (f x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact (ih (step a x)).trans (by rw [hf]; rfl)

/-- 2. Through such a map, with the reading read through it, one future is one future of the images. -/
theorem through_a_map_that_moves_with_the_steps_one_future_is_one_future_of_the_images {S' : Type}
    (step : A → S → S) (read : S → O) (step' : A → S' → S') (read' : S' → O) (f : S → S')
    (hf : ∀ a x, f (step a x) = step' a (f x)) (hr : ∀ x, read x = read' (f x)) (x y : S) :
    SameFuture step read x y ↔ SameFuture step' read' (f x) (f y) := by
  constructor
  · intro h w
    have := h w
    rwa [hr, hr, a_map_that_moves_with_the_steps_carries_runs step step' f hf,
      a_map_that_moves_with_the_steps_carries_runs step step' f hf] at this
  · intro h w
    rw [hr, hr, a_map_that_moves_with_the_steps_carries_runs step step' f hf,
      a_map_that_moves_with_the_steps_carries_runs step step' f hf]
    exact h w

/-- 3. A map onto, moving with the steps and carrying the reading, keeps the count of causal states. -/
theorem a_map_onto_that_moves_with_the_steps_and_carries_the_reading_keeps_the_count_of_causal_states
    {S' : Type} (step : A → S → S) (read : S → O) (step' : A → S' → S') (read' : S' → O) (f : S → S')
    (hon : Function.Surjective f) (hf : ∀ a x, f (step a x) = step' a (f x)) (hr : ∀ x, read x = read' (f x)) :
    Nat.card (CausalState step read) = Nat.card (CausalState step' read') := by
  have iff := through_a_map_that_moves_with_the_steps_one_future_is_one_future_of_the_images step read step'
    read' f hf hr
  let e : CausalState step read → CausalState step' read' :=
    Quotient.lift (fun x => Quotient.mk (futureSetoid step' read') (f x))
      (fun x y h => Quotient.sound ((iff x y).1 h))
  have he : Function.Bijective e := by
    constructor
    · intro p q hpq
      induction p using Quotient.inductionOn with
      | h x =>
        induction q using Quotient.inductionOn with
        | h y => exact Quotient.sound ((iff x y).2 (Quotient.exact hpq))
    · intro q
      induction q using Quotient.inductionOn with
      | h y =>
        obtain ⟨x, rfl⟩ := hon y
        exact ⟨Quotient.mk _ x, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective e he)

end APFSib.Predictor

namespace APFSib.E4Ring

open LawsOfForm APFSib.Predictor APFMark.Inside APFPaper1.Continuation

/-- 4. Read at the cell inside the mark and the ring, each move made by its wire is the move. -/
theorem each_move_made_by_its_wire_reads_as_the_move (m : Bool) (x : APFMark.Inside.St modulator) :
    readsCell (wireMove m x) = move m (readsCell x) := by
  cases m
  · have f1 : value ((runWire modulator.dims (feedBack modulator 0 0) x).2 0) = !(value (x.2 0)) :=
      the_feed_back_of_a_mark_turns_the_cell_inside_it_over modulator 0 0
        the_modulators_place_has_a_mark_with_its_cell_inside x
    have f2 : (fun k : Fin 8 => value ((runWire modulator.dims (feedBack modulator 0 0) x).2 k.succ)) =
        fun k : Fin 8 => value (x.2 k.succ) :=
      funext fun k => congrArg value
        (the_feed_back_leaves_every_other_cell_off_the_list_as_drawn modulator 0 0 x k.succ
          (Fin.succ_ne_zero k))
    exact Prod.ext f1 f2
  · have e := one_step_of_the_ring_wire_reads_as_the_archives_ring_step cellIn x
    have h0 := (one_step_of_the_ring_wire_leaves_the_places_cell_and_the_cell_inside_its_mark cellIn x).2
    exact Prod.ext (congrArg value h0) e

/-- 5. A word of moves made by wires reads as the word of moves. -/
theorem a_word_of_moves_made_by_wires_reads_as_the_word_of_moves (w : List Bool)
    (x : APFMark.Inside.St modulator) : readsCell (run wireMove w x) = run move w (readsCell x) :=
  a_map_that_moves_with_the_steps_carries_runs wireMove move readsCell
    each_move_made_by_its_wire_reads_as_the_move w x

/-- 6. Each move, as a word of one wire, can follow every state. -/
theorem each_move_can_follow_every_state (m : Bool) (x : APFMark.Inside.St modulator) :
    APFMark.Words.InClass modulator x
      (APFMark.Words.one modulator (APFMark.Words.Fr.wire modulator (moveWire m))) :=
  APFMark.Words.every_wire_can_follow_every_state modulator (moveWire m) x

theorem a_word_of_moves_runs_from_every_state (w : List Bool) (x : APFMark.Inside.St modulator) :
    Executes APFMark.Words.step (movesRun w) x (run wireMove w x) := by
  induction w generalizing x with
  | nil => exact rfl
  | cons m w ih => exact ⟨wireMove m x, ⟨trivial, rfl⟩, ih (wireMove m x)⟩

theorem every_word_of_moves_can_follow_every_state (w : List Bool) (x : APFMark.Inside.St modulator) :
    APFMark.Words.InClass modulator x ⟨modulator, movesRun w⟩ :=
  (APFMark.Words.a_word_can_follow_exactly_when_it_runs modulator x _).2
    ⟨_, a_word_of_moves_runs_from_every_state w x⟩

/-- 7. Every side and ring is read off some state of the modulator. -/
theorem every_side_and_ring_is_read_off_some_state_of_the_modulator :
    Function.Surjective (readsCell : APFMark.Inside.St modulator → St) := by
  intro z
  obtain ⟨b, s⟩ := z
  refine ⟨(fun _ => Form.blank, fun j => Fin.cases (if b then marked else Form.blank)
    (fun k => if s k then marked else Form.blank) j), Prod.ext ?_ (funext fun k => ?_)⟩
  · cases b <;> rfl
  · show value (if s k then marked else Form.blank) = s k
    cases s k <;> rfl

/-- 8. The modulator's reached states read as exactly the reached states. -/
theorem a_reached_state_of_the_modulator_reads_as_a_reached_state {x : APFMark.Inside.St modulator}
    (h : WReached x) : Reached (readsCell x) := by
  induction h with
  | fromRest j hx => rw [hx]; exact Reached.fromRest j
  | byMove m _ ih => rw [each_move_made_by_its_wire_reads_as_the_move]; exact Reached.byMove m ih

theorem every_reached_state_is_read_off_a_reached_state_of_the_modulator {z : St} (h : Reached z) :
    ∃ x, WReached x ∧ readsCell x = z := by
  induction h with
  | fromRest j =>
    obtain ⟨x, hx⟩ := every_side_and_ring_is_read_off_some_state_of_the_modulator (rest j)
    exact ⟨x, WReached.fromRest j hx, hx⟩
  | byMove m _ ih =>
    obtain ⟨x, hx, rfl⟩ := ih
    exact ⟨wireMove m x, WReached.byMove m hx, each_move_made_by_its_wire_reads_as_the_move m x⟩

/-- The reading map on reached states. -/
theorem the_reached_reading_is_onto :
    Function.Surjective (fun x : WSt => (⟨readsCell x.1, a_reached_state_of_the_modulator_reads_as_a_reached_state x.2⟩ : RSt)) := by
  intro z
  obtain ⟨x, hx, he⟩ := every_reached_state_is_read_off_a_reached_state_of_the_modulator z.2
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

theorem the_reached_reading_moves_with_the_moves (m : Bool) (x : WSt) :
    (⟨readsCell (wReachMove m x).1, a_reached_state_of_the_modulator_reads_as_a_reached_state (wReachMove m x).2⟩ : RSt) =
      reachMove m ⟨readsCell x.1, a_reached_state_of_the_modulator_reads_as_a_reached_state x.2⟩ :=
  Subtype.ext (each_move_made_by_its_wire_reads_as_the_move m x.1)

/-- 9. Read at marks 3 and 7, the modulator's reached states have 47 causal states. -/
theorem in_word_form_read_at_marks_3_and_7_the_modulators_reached_states_have_47_causal_states :
    Nat.card (CausalState wReachMove wMarks37) = 47 := by
  rw [a_map_onto_that_moves_with_the_steps_and_carries_the_reading_keeps_the_count_of_causal_states
    wReachMove wMarks37 reachMove marks37 _ the_reached_reading_is_onto the_reached_reading_moves_with_the_moves
    (fun _ => rfl)]
  exact read_at_marks_3_and_7_the_reached_states_have_47_causal_states

theorem in_word_form_read_at_mark_3_alone_the_modulators_reached_states_have_43_causal_states :
    Nat.card (CausalState wReachMove wMark3) = 43 := by
  rw [a_map_onto_that_moves_with_the_steps_and_carries_the_reading_keeps_the_count_of_causal_states
    wReachMove wMark3 reachMove mark3 _ the_reached_reading_is_onto the_reached_reading_moves_with_the_moves
    (fun _ => rfl)]
  exact read_at_mark_3_alone_the_reached_states_have_43_causal_states

theorem in_word_form_read_at_all_eight_marks_every_reached_state_of_the_modulator_reads_as_its_own_causal_state :
    Nat.card (CausalState wReachMove wMarksAll) = 118 := by
  rw [a_map_onto_that_moves_with_the_steps_and_carries_the_reading_keeps_the_count_of_causal_states
    wReachMove wMarksAll reachMove marksAll _ the_reached_reading_is_onto the_reached_reading_moves_with_the_moves
    (fun _ => rfl)]
  exact read_at_all_eight_marks_every_reached_state_is_its_own_causal_state

theorem in_word_form_read_at_marks_3_and_7_the_modulators_states_have_149_causal_states :
    Nat.card (CausalState wireMove (fun x : APFMark.Inside.St modulator => rawMarks37 (readsCell x))) = 149 := by
  rw [a_map_onto_that_moves_with_the_steps_and_carries_the_reading_keeps_the_count_of_causal_states
    wireMove _ move rawMarks37 readsCell every_side_and_ring_is_read_off_some_state_of_the_modulator
    each_move_made_by_its_wire_reads_as_the_move (fun _ => rfl)]
  exact read_at_marks_3_and_7_the_512_states_have_149_causal_states

theorem in_word_form_read_at_mark_3_alone_the_modulators_states_have_135_causal_states :
    Nat.card (CausalState wireMove (fun x : APFMark.Inside.St modulator => rawMark3 (readsCell x))) = 135 := by
  rw [a_map_onto_that_moves_with_the_steps_and_carries_the_reading_keeps_the_count_of_causal_states
    wireMove _ move rawMark3 readsCell every_side_and_ring_is_read_off_some_state_of_the_modulator
    each_move_made_by_its_wire_reads_as_the_move (fun _ => rfl)]
  exact read_at_mark_3_alone_the_512_states_have_135_causal_states

end APFSib.E4Ring
