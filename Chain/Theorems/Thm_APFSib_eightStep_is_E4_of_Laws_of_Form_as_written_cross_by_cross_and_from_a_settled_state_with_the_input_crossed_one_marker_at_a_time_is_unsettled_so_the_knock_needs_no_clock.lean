/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-06; not gated, not reviewed)
name: APFSib_eightStep_is_E4_of_Laws_of_Form_as_written_cross_by_cross_and_from_a_settled_state_with_the_input_crossed_one_marker_at_a_time_is_unsettled_so_the_knock_needs_no_clock
title: The archive's eightStep is E4 of Laws of Form as written on page 66, cross by cross, under a renaming
 of its eight crosses. And from a settled state with the input crossed, exactly one marker is unsettled at
 each of four stages, so every order of settling is the step's own run and the knock needs no clock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 07:25 Pacific: "See note from builder, then
 proceed wit he suggested Spencer brown review". A direction; not a ruling. The builder's note, his MSG 113
 of 07:28: a check of eightStep against Chapter 11 of Laws of Form, wire by wire; no check against the text
 is on file at either seat; the text is not in the tree.
 THE TEXT. G. Spencer-Brown, Laws of Form, Julian Press, New York, 1972, pages 65 to 68, read from the
 author's own copy (the file the archive pins, sha256
 1d1112350b9cf616a52bd406284f05a7fa8efe54dab6cbd37b21c005ba3928eb). E4 is written on page 66 as eight
 crosses with re-entry lines, and drawn again on page 67 with markers and leads.
 ON FILE, imported and not changed. The archive's Def_LawsOfForm_Modulator (nor2, eightStep, settle). The
 builder's file of 25 November (APFPaper5.K1): a settled state at each input is one of two; the four settled
 states in their order; one half wave of the modulator.
 ON FILE, named and not repeated. The builder's row 416: from a held state with the input crossed, the ring
 run four or more steps is the knock's ring, and three steps are not enough. That is of the step taken on
 all eight markers at once.
 Searched for and not found on file: E4 as written; any statement on the order in which markers settle, or
 on how many are unsettled at a time.
status: PROVED, of the archive's eightStep and this seat's transcription e4Step. That the transcription is
 what the page prints is a reading, made by eye and by a trace of the page's lines, and is not proved here.
statement: in words. A marker is unsettled where the step would turn it.
 1. EACH CROSS OF E4 AS WRITTEN IS ITS MARKER OF THE DRAWING: one step of E4 as written is one step of
    eightStep, read through the renaming.
 2. AND THE OTHER WAY: one step of eightStep is one step of E4 as written, read back.
 3. The two renamings undo each other.
 4. FROM A SETTLED STATE WITH THE INPUT CROSSED, EXACTLY ONE MARKER IS UNSETTLED AT EACH OF FOUR STAGES.
 5. Where exactly one marker is unsettled, every move in any order is the step.
 6. SO EVERY RUN IN ANY ORDER, from a settled state with the input crossed, IS THE STEP'S OWN RUN, AND IT
    HAS AT MOST FOUR MOVES.
 7. A RUN CAN STOP ONLY AFTER FOUR MOVES: before that a move is open, and after it none is.
note: What it shows. The wiring of eightStep is E4's, under a renaming, on this seat's reading of page 66.
 And the one thing the archive adds to the text, that all eight markers step at once, is not used by the
 knock: from a settled state with the input crossed the markers turn one after another down a single line of
 four, whatever the order allowed. WHAT IT DOES NOT SHOW. Anything from a state that is not settled, where
 several markers can be unsettled together and the order can tell. Anything of an input that crosses again
 before the four moves are done. Anything of the six-marker circuit of page 68. That a held state of the
 inputs' contexts is this circuit. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFSib_E4OfLawsOfFormAsWrittenOnPage66CrossByCrossItsRenamingToTheDrawingOfPage67AndOneMoveInAnyOrder
import Theorems.Thm_APFPaper5_K1_Spencer_Browns_modulator_steps_its_two_outputs_by_the_quarter_turn_his_crossing_fed_back_is_one_distinction_turned_over_and_his_memory_settles

set_option autoImplicit false

namespace APFSib.E4AsWritten

open LawsOfForm
open APFPaper5.K1

/-- **1. Each cross of E4 as written is its marker of the drawing.** One step of E4 as written is one step
of eightStep read through the renaming. The order of the two things under a cross is all that differs. -/
theorem one_step_of_E4_as_written_is_one_step_of_eightStep_read_through_the_renaming (a : Bool)
    (c : Fin 8 → Bool) :
    e4Step a c = fun k => eightStep a (fun j => c (writtenAs j)) (drawnAs k) := by
  have comm : ∀ x y : Bool, nor2 x y = nor2 y x := by decide
  funext k
  fin_cases k
  · show nor2 (c 1) (c 4) = nor2 (c 4) (c 1)
    exact comm _ _
  · show nor2 (c 2) (c 3) = nor2 (c 3) (c 2)
    exact comm _ _
  · show nor2 (c 3) (c 6) = nor2 (c 6) (c 3)
    exact comm _ _
  · show nor2 (c 4) a = nor2 a (c 4)
    exact comm _ _
  · rfl
  · show nor2 (c 6) (c 7) = nor2 (c 7) (c 6)
    exact comm _ _
  · rfl
  · show nor2 (c 0) a = nor2 a (c 0)
    exact comm _ _

/-- **2. And the other way.** One step of eightStep is one step of E4 as written, read back. -/
theorem one_step_of_eightStep_is_one_step_of_E4_as_written_read_back (a : Bool) (s : Fin 8 → Bool) :
    eightStep a s = fun j => e4Step a (fun k => s (drawnAs k)) (writtenAs j) := by
  have comm : ∀ x y : Bool, nor2 x y = nor2 y x := by decide
  funext j
  fin_cases j
  · show nor2 a (s 7) = nor2 (s 7) a
    exact comm _ _
  · show nor2 (s 0) (s 2) = nor2 (s 2) (s 0)
    exact comm _ _
  · rfl
  · show nor2 (s 2) (s 4) = nor2 (s 4) (s 2)
    exact comm _ _
  · show nor2 a (s 6) = nor2 (s 6) a
    exact comm _ _
  · show nor2 (s 4) (s 3) = nor2 (s 3) (s 4)
    exact comm _ _
  · rfl
  · show nor2 (s 6) (s 5) = nor2 (s 5) (s 6)
    exact comm _ _

/-- **3. The two renamings undo each other.** -/
theorem the_two_renamings_undo_each_other :
    (∀ k, writtenAs (drawnAs k) = k) ∧ ∀ j, drawnAs (writtenAs j) = j := by
  decide

/-- **4. From a settled state with the input crossed, exactly one marker is unsettled at each of four
stages.** The stages are the state itself and the step taken once, twice and three times. -/
theorem from_a_settled_state_with_the_input_crossed_exactly_one_marker_is_unsettled_at_each_of_four_stages
    (a : Bool) (s : Fin 8 → Bool) (hs : eightStep (!a) s = s) (k : Nat) (hk : k < 4) :
    ∃! i, eightStep a (settle eightStep a k s) i ≠ settle eightStep a k s i := by
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  cases a
  · rcases settled_at_marked_input_is_one_of_two s hs with rfl | rfl <;>
      rcases hk4 with rfl | rfl | rfl | rfl <;> (unfold ExistsUnique; decide)
  · rcases settled_at_unmarked_input_is_one_of_two s hs with rfl | rfl <;>
      rcases hk4 with rfl | rfl | rfl | rfl <;> (unfold ExistsUnique; decide)

/-- **5. Where exactly one marker is unsettled, every move in any order is the step.** -/
theorem where_exactly_one_marker_is_unsettled_every_move_in_any_order_is_the_step (a : Bool)
    (s : Fin 8 → Bool) (h1 : ∃! i, eightStep a s i ≠ s i) (s' : Fin 8 → Bool) :
    TurnsSome a s s' ↔ s' = eightStep a s := by
  obtain ⟨i, hi, huniq⟩ := h1
  constructor
  · rintro ⟨hne, hall⟩
    have hex : ∃ j, s' j ≠ s j := by
      by_contra hno
      exact hne (funext fun j => not_not.mp (fun hj => hno ⟨j, hj⟩))
    obtain ⟨j, hj⟩ := hex
    have hjstep : s' j = eightStep a s j := (hall j).resolve_left hj
    have hjun : eightStep a s j ≠ s j := by
      rw [← hjstep]
      exact hj
    have hji : j = i := huniq j hjun
    funext m
    by_cases hm : m = i
    · rw [hm, ← hji]
      exact hjstep
    · have hsm : eightStep a s m = s m := not_not.mp (fun h => hm (huniq m h))
      rcases hall m with h | h
      · rw [h, hsm]
      · exact h
  · rintro rfl
    exact ⟨fun h => hi (congrFun h i), fun _ => Or.inr rfl⟩

/-- **6. So every run in any order, from a settled state with the input crossed, is the step's own run, and
it has at most four moves.** A run is a row of states, each got from the one before by one move in any
order. -/
theorem every_run_in_any_order_from_a_settled_state_with_the_input_crossed_is_the_steps_own_run_of_at_most_four_moves
    (a : Bool) (s : Fin 8 → Bool) (hs : eightStep (!a) s = s) (r : Nat → Fin 8 → Bool) (n : Nat)
    (h0 : r 0 = s) (hr : ∀ j, j < n → TurnsSome a (r j) (r (j + 1))) :
    n ≤ 4 ∧ ∀ j, j ≤ n → r j = settle eightStep a j s := by
  have key : ∀ j, j ≤ n → j ≤ 4 → r j = settle eightStep a j s := by
    intro j
    induction j with
    | zero => intro _ _; exact h0
    | succ j ih =>
      intro hjn hj4
      have hj : r j = settle eightStep a j s := ih (by omega) (by omega)
      have hmove := hr j (by omega)
      rw [hj] at hmove
      exact (where_exactly_one_marker_is_unsettled_every_move_in_any_order_is_the_step a _
        (from_a_settled_state_with_the_input_crossed_exactly_one_marker_is_unsettled_at_each_of_four_stages
          a s hs j (by omega)) _).mp hmove
  have hn : n ≤ 4 := by
    by_contra hcon
    have h4 : r 4 = settle eightStep a 4 s := key 4 (by omega) (le_refl 4)
    obtain ⟨hne, hall⟩ := hr 4 (by omega)
    have hset : eightStep a (settle eightStep a 4 s) = settle eightStep a 4 s :=
      (one_half_wave_of_the_modulator a 4 (le_refl 4) s hs).1
    apply hne
    funext m
    rcases hall m with h | h
    · exact h
    · rw [h, h4]
      exact congrFun hset m
  exact ⟨hn, fun j hj => key j hj (by omega)⟩

/-- **7. A run can stop only after four moves.** At each of the four stages a move is open, the step's own;
and after the fourth no move is. -/
theorem a_run_in_any_order_can_stop_only_after_four_moves (a : Bool) (s : Fin 8 → Bool)
    (hs : eightStep (!a) s = s) :
    (∀ k, k < 4 → TurnsSome a (settle eightStep a k s) (settle eightStep a (k + 1) s)) ∧
      ∀ s', ¬ TurnsSome a (settle eightStep a 4 s) s' := by
  refine ⟨fun k hk => ?_, fun s' hmove => ?_⟩
  · exact (where_exactly_one_marker_is_unsettled_every_move_in_any_order_is_the_step a _
      (from_a_settled_state_with_the_input_crossed_exactly_one_marker_is_unsettled_at_each_of_four_stages
        a s hs k hk) _).mpr rfl
  · obtain ⟨hne, hall⟩ := hmove
    have hset : eightStep a (settle eightStep a 4 s) = settle eightStep a 4 s :=
      (one_half_wave_of_the_modulator a 4 (le_refl 4) s hs).1
    apply hne
    funext m
    rcases hall m with h | h
    · exact h
    · rw [h]
      exact congrFun hset m

end APFSib.E4AsWritten
