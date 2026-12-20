/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_on_K1s_ring_of_all_512_states_read_at_marks_3_and_7_there_are_149_causal_states
title: On K1's ring, of all 512 states, read at marks 3 and 7 there are 149 causal states
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 08:06 ("keep going until it's done"). The same machine as the file on the
 reached states, on every state, reached or not; split into three files to keep each build under the 4 GB limit
 (record 176).
status: theorems on supplied definitions and checked data. Research under record 196; no count change.
statement: in words.
 1. (read_at_marks_3_and_7_the_512_states_have_149_causal_states)
 The rest are checks, each a finite table evaluated by the kernel in runs.
note: Over all 512 states the outputs keep 149 futures apart; over the 118 reached states, 47. Context for the
 reached count, nothing more.

 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_on_K1s_ring_there_are_512_states_and_read_at_all_eight_marks_each_is_its_own_causal_state

set_option autoImplicit false

namespace APFSib.E4Ring

open LawsOfForm APFSib.Predictor

/-- On all states, read at marks 3 and 7: the classes move with the moves, read as their states, and number 149; checked in eight runs of 64 codes. -/
theorem on_all_states_the_classes_at_marks_3_and_7_hold_0 : (List.range' (0) 64).all (fun k => decide ((∀ m, look clsrawmarks37 (code (move m (ofCode k))) = look (tabrawmarks37 m) (look clsrawmarks37 (code (ofCode k)))) ∧
    rawMarks37 (ofCode k) = rdrawmarks37.getD (look clsrawmarks37 (code (ofCode k))) (false, false) ∧
    look clsrawmarks37 (code (ofCode k)) < 149)) = true := by
  decide +kernel

theorem on_all_states_the_classes_at_marks_3_and_7_hold_1 : (List.range' (64) 64).all (fun k => decide ((∀ m, look clsrawmarks37 (code (move m (ofCode k))) = look (tabrawmarks37 m) (look clsrawmarks37 (code (ofCode k)))) ∧
    rawMarks37 (ofCode k) = rdrawmarks37.getD (look clsrawmarks37 (code (ofCode k))) (false, false) ∧
    look clsrawmarks37 (code (ofCode k)) < 149)) = true := by
  decide +kernel

theorem on_all_states_the_classes_at_marks_3_and_7_hold_2 : (List.range' (2 * 64) 64).all (fun k => decide ((∀ m, look clsrawmarks37 (code (move m (ofCode k))) = look (tabrawmarks37 m) (look clsrawmarks37 (code (ofCode k)))) ∧
    rawMarks37 (ofCode k) = rdrawmarks37.getD (look clsrawmarks37 (code (ofCode k))) (false, false) ∧
    look clsrawmarks37 (code (ofCode k)) < 149)) = true := by
  decide +kernel

theorem on_all_states_the_classes_at_marks_3_and_7_hold_3 : (List.range' (3 * 64) 64).all (fun k => decide ((∀ m, look clsrawmarks37 (code (move m (ofCode k))) = look (tabrawmarks37 m) (look clsrawmarks37 (code (ofCode k)))) ∧
    rawMarks37 (ofCode k) = rdrawmarks37.getD (look clsrawmarks37 (code (ofCode k))) (false, false) ∧
    look clsrawmarks37 (code (ofCode k)) < 149)) = true := by
  decide +kernel

theorem on_all_states_the_classes_at_marks_3_and_7_hold_4 : (List.range' (4 * 64) 64).all (fun k => decide ((∀ m, look clsrawmarks37 (code (move m (ofCode k))) = look (tabrawmarks37 m) (look clsrawmarks37 (code (ofCode k)))) ∧
    rawMarks37 (ofCode k) = rdrawmarks37.getD (look clsrawmarks37 (code (ofCode k))) (false, false) ∧
    look clsrawmarks37 (code (ofCode k)) < 149)) = true := by
  decide +kernel

theorem on_all_states_the_classes_at_marks_3_and_7_hold_5 : (List.range' (5 * 64) 64).all (fun k => decide ((∀ m, look clsrawmarks37 (code (move m (ofCode k))) = look (tabrawmarks37 m) (look clsrawmarks37 (code (ofCode k)))) ∧
    rawMarks37 (ofCode k) = rdrawmarks37.getD (look clsrawmarks37 (code (ofCode k))) (false, false) ∧
    look clsrawmarks37 (code (ofCode k)) < 149)) = true := by
  decide +kernel

theorem on_all_states_the_classes_at_marks_3_and_7_hold_6 : (List.range' (6 * 64) 64).all (fun k => decide ((∀ m, look clsrawmarks37 (code (move m (ofCode k))) = look (tabrawmarks37 m) (look clsrawmarks37 (code (ofCode k)))) ∧
    rawMarks37 (ofCode k) = rdrawmarks37.getD (look clsrawmarks37 (code (ofCode k))) (false, false) ∧
    look clsrawmarks37 (code (ofCode k)) < 149)) = true := by
  decide +kernel

theorem on_all_states_the_classes_at_marks_3_and_7_hold_7 : (List.range' (7 * 64) 64).all (fun k => decide ((∀ m, look clsrawmarks37 (code (move m (ofCode k))) = look (tabrawmarks37 m) (look clsrawmarks37 (code (ofCode k)))) ∧
    rawMarks37 (ofCode k) = rdrawmarks37.getD (look clsrawmarks37 (code (ofCode k))) (false, false) ∧
    look clsrawmarks37 (code (ofCode k)) < 149)) = true := by
  decide +kernel

theorem on_all_states_the_classes_at_marks_3_and_7_move_read_and_number_149 :
    (List.range 512).all (fun k => decide ((∀ m, look clsrawmarks37 (code (move m (ofCode k))) = look (tabrawmarks37 m) (look clsrawmarks37 (code (ofCode k)))) ∧
    rawMarks37 (ofCode k) = rdrawmarks37.getD (look clsrawmarks37 (code (ofCode k))) (false, false) ∧
    look clsrawmarks37 (code (ofCode k)) < 149)) = true :=
  a_check_in_eight_runs_is_a_check_of_all _ 64 on_all_states_the_classes_at_marks_3_and_7_hold_0 on_all_states_the_classes_at_marks_3_and_7_hold_1 on_all_states_the_classes_at_marks_3_and_7_hold_2 on_all_states_the_classes_at_marks_3_and_7_hold_3 on_all_states_the_classes_at_marks_3_and_7_hold_4 on_all_states_the_classes_at_marks_3_and_7_hold_5 on_all_states_the_classes_at_marks_3_and_7_hold_6 on_all_states_the_classes_at_marks_3_and_7_hold_7

theorem on_all_states_every_class_at_marks_3_and_7_is_met : (List.range 149).all (fun i =>
    decide (repsrawmarks37.getD i 0 < 512) && look clsrawmarks37 (repsrawmarks37.getD i 0) == i) = true := by
  decide +kernel

/-- Read at marks 3 and 7: two classes are parted; checked in eight runs of rows. -/
theorem on_all_states_the_words_at_marks_3_and_7_part_the_rows_0 : (List.range' (0) 19).all (fun i => (pairsOf 149 i).all (sepOK (fun m i => look (tabrawmarks37 m) i)
    (fun i => rdrawmarks37.getD i (false, false)) seprawmarks37)) = true := by
  decide +kernel

theorem on_all_states_the_words_at_marks_3_and_7_part_the_rows_1 : (List.range' (19) 19).all (fun i => (pairsOf 149 i).all (sepOK (fun m i => look (tabrawmarks37 m) i)
    (fun i => rdrawmarks37.getD i (false, false)) seprawmarks37)) = true := by
  decide +kernel

theorem on_all_states_the_words_at_marks_3_and_7_part_the_rows_2 : (List.range' (2 * 19) 19).all (fun i => (pairsOf 149 i).all (sepOK (fun m i => look (tabrawmarks37 m) i)
    (fun i => rdrawmarks37.getD i (false, false)) seprawmarks37)) = true := by
  decide +kernel

theorem on_all_states_the_words_at_marks_3_and_7_part_the_rows_3 : (List.range' (3 * 19) 19).all (fun i => (pairsOf 149 i).all (sepOK (fun m i => look (tabrawmarks37 m) i)
    (fun i => rdrawmarks37.getD i (false, false)) seprawmarks37)) = true := by
  decide +kernel

theorem on_all_states_the_words_at_marks_3_and_7_part_the_rows_4 : (List.range' (4 * 19) 19).all (fun i => (pairsOf 149 i).all (sepOK (fun m i => look (tabrawmarks37 m) i)
    (fun i => rdrawmarks37.getD i (false, false)) seprawmarks37)) = true := by
  decide +kernel

theorem on_all_states_the_words_at_marks_3_and_7_part_the_rows_5 : (List.range' (5 * 19) 19).all (fun i => (pairsOf 149 i).all (sepOK (fun m i => look (tabrawmarks37 m) i)
    (fun i => rdrawmarks37.getD i (false, false)) seprawmarks37)) = true := by
  decide +kernel

theorem on_all_states_the_words_at_marks_3_and_7_part_the_rows_6 : (List.range' (6 * 19) 19).all (fun i => (pairsOf 149 i).all (sepOK (fun m i => look (tabrawmarks37 m) i)
    (fun i => rdrawmarks37.getD i (false, false)) seprawmarks37)) = true := by
  decide +kernel

theorem on_all_states_the_words_at_marks_3_and_7_part_the_rows_7 : (List.range' (7 * 19) 19).all (fun i => (pairsOf 149 i).all (sepOK (fun m i => look (tabrawmarks37 m) i)
    (fun i => rdrawmarks37.getD i (false, false)) seprawmarks37)) = true := by
  decide +kernel

theorem on_all_states_the_words_at_marks_3_and_7_part_every_two_classes : (allPairs 149).all (sepOK (fun m i => look (tabrawmarks37 m) i)
    (fun i => rdrawmarks37.getD i (false, false)) seprawmarks37) = true :=
  a_check_of_the_rows_is_a_check_of_the_pairs 149 (8 * 19) (by norm_num) _
    (a_check_in_eight_runs_is_a_check_of_all _ 19 on_all_states_the_words_at_marks_3_and_7_part_the_rows_0 on_all_states_the_words_at_marks_3_and_7_part_the_rows_1 on_all_states_the_words_at_marks_3_and_7_part_the_rows_2 on_all_states_the_words_at_marks_3_and_7_part_the_rows_3 on_all_states_the_words_at_marks_3_and_7_part_the_rows_4 on_all_states_the_words_at_marks_3_and_7_part_the_rows_5 on_all_states_the_words_at_marks_3_and_7_part_the_rows_6 on_all_states_the_words_at_marks_3_and_7_part_the_rows_7)

theorem read_at_marks_3_and_7_the_512_states_have_149_causal_states : Nat.card (CausalState move rawMarks37) = 149 := by
  have hall := what_holds_at_every_number_below_512_holds_at_every_state
    (fun z => (∀ m, look clsrawmarks37 (code (move m z)) = look (tabrawmarks37 m) (look clsrawmarks37 (code z))) ∧
      rawMarks37 z = rdrawmarks37.getD (look clsrawmarks37 (code z)) (false, false) ∧ look clsrawmarks37 (code z) < 149)
    on_all_states_the_classes_at_marks_3_and_7_move_read_and_number_149
  exact a_class_map_that_moves_with_the_steps_and_reads_with_the_reading_with_words_parting_its_classes_counts_the_causal_states
    move rawMarks37 149 (fun z => look clsrawmarks37 (code z)) (fun m i => look (tabrawmarks37 m) i) (fun i => rdrawmarks37.getD i (false, false))
    (fun m z => (hall z).1 m) (fun z => (hall z).2.1) (fun z => (hall z).2.2)
    (a_class_with_a_listed_code_is_met_by_some_state 149 clsrawmarks37 repsrawmarks37 on_all_states_every_class_at_marks_3_and_7_is_met)
    (the_listed_words_part_every_two_classes 149 _ _ _ on_all_states_the_words_at_marks_3_and_7_part_every_two_classes)

end APFSib.E4Ring
