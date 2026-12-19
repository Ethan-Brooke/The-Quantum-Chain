/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_on_K1s_ring_of_all_512_states_the_classes_at_mark_3_move_with_the_moves_read_as_their_states_and_are_each_met
title: On K1's ring, of all 512 states, the classes at mark 3 move with the moves, read as their states, and are each
 met
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 09:43 ("continue to push at any remaining limits"). Split from the file on
 mark 3 over all 512 states, to give its build more room under the 4 GB limit (record 176).
status: theorems on supplied definitions and checked data. Research under record 196; no count change.
statement: in words. The checks for mark 3 over all 512 states, but the parting words: the classes move with the
 moves, read as their states and number 135 (in eight runs of 64 codes); each class is met by a listed code.
note: Used by the file on mark 3 over all 512 states.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_on_K1s_ring_there_are_512_states_and_read_at_all_eight_marks_each_is_its_own_causal_state

set_option autoImplicit false

namespace APFSib.E4Ring

open LawsOfForm APFSib.Predictor

/-- On all states, read at mark 3: the classes move with the moves, read as their states, and number 135; checked in eight runs of 64 codes. -/
theorem on_all_states_the_classes_at_mark_3_hold_0 : (List.range' (0) 64).all (fun k => decide ((∀ m, look clsrawmark3 (code (move m (ofCode k))) = look (tabrawmark3 m) (look clsrawmark3 (code (ofCode k)))) ∧
    rawMark3 (ofCode k) = rdrawmark3.getD (look clsrawmark3 (code (ofCode k))) false ∧
    look clsrawmark3 (code (ofCode k)) < 135)) = true := by
  decide +kernel

theorem on_all_states_the_classes_at_mark_3_hold_1 : (List.range' (64) 64).all (fun k => decide ((∀ m, look clsrawmark3 (code (move m (ofCode k))) = look (tabrawmark3 m) (look clsrawmark3 (code (ofCode k)))) ∧
    rawMark3 (ofCode k) = rdrawmark3.getD (look clsrawmark3 (code (ofCode k))) false ∧
    look clsrawmark3 (code (ofCode k)) < 135)) = true := by
  decide +kernel

theorem on_all_states_the_classes_at_mark_3_hold_2 : (List.range' (2 * 64) 64).all (fun k => decide ((∀ m, look clsrawmark3 (code (move m (ofCode k))) = look (tabrawmark3 m) (look clsrawmark3 (code (ofCode k)))) ∧
    rawMark3 (ofCode k) = rdrawmark3.getD (look clsrawmark3 (code (ofCode k))) false ∧
    look clsrawmark3 (code (ofCode k)) < 135)) = true := by
  decide +kernel

theorem on_all_states_the_classes_at_mark_3_hold_3 : (List.range' (3 * 64) 64).all (fun k => decide ((∀ m, look clsrawmark3 (code (move m (ofCode k))) = look (tabrawmark3 m) (look clsrawmark3 (code (ofCode k)))) ∧
    rawMark3 (ofCode k) = rdrawmark3.getD (look clsrawmark3 (code (ofCode k))) false ∧
    look clsrawmark3 (code (ofCode k)) < 135)) = true := by
  decide +kernel

theorem on_all_states_the_classes_at_mark_3_hold_4 : (List.range' (4 * 64) 64).all (fun k => decide ((∀ m, look clsrawmark3 (code (move m (ofCode k))) = look (tabrawmark3 m) (look clsrawmark3 (code (ofCode k)))) ∧
    rawMark3 (ofCode k) = rdrawmark3.getD (look clsrawmark3 (code (ofCode k))) false ∧
    look clsrawmark3 (code (ofCode k)) < 135)) = true := by
  decide +kernel

theorem on_all_states_the_classes_at_mark_3_hold_5 : (List.range' (5 * 64) 64).all (fun k => decide ((∀ m, look clsrawmark3 (code (move m (ofCode k))) = look (tabrawmark3 m) (look clsrawmark3 (code (ofCode k)))) ∧
    rawMark3 (ofCode k) = rdrawmark3.getD (look clsrawmark3 (code (ofCode k))) false ∧
    look clsrawmark3 (code (ofCode k)) < 135)) = true := by
  decide +kernel

theorem on_all_states_the_classes_at_mark_3_hold_6 : (List.range' (6 * 64) 64).all (fun k => decide ((∀ m, look clsrawmark3 (code (move m (ofCode k))) = look (tabrawmark3 m) (look clsrawmark3 (code (ofCode k)))) ∧
    rawMark3 (ofCode k) = rdrawmark3.getD (look clsrawmark3 (code (ofCode k))) false ∧
    look clsrawmark3 (code (ofCode k)) < 135)) = true := by
  decide +kernel

theorem on_all_states_the_classes_at_mark_3_hold_7 : (List.range' (7 * 64) 64).all (fun k => decide ((∀ m, look clsrawmark3 (code (move m (ofCode k))) = look (tabrawmark3 m) (look clsrawmark3 (code (ofCode k)))) ∧
    rawMark3 (ofCode k) = rdrawmark3.getD (look clsrawmark3 (code (ofCode k))) false ∧
    look clsrawmark3 (code (ofCode k)) < 135)) = true := by
  decide +kernel

theorem on_all_states_the_classes_at_mark_3_move_read_and_number_135 :
    (List.range 512).all (fun k => decide ((∀ m, look clsrawmark3 (code (move m (ofCode k))) = look (tabrawmark3 m) (look clsrawmark3 (code (ofCode k)))) ∧
    rawMark3 (ofCode k) = rdrawmark3.getD (look clsrawmark3 (code (ofCode k))) false ∧
    look clsrawmark3 (code (ofCode k)) < 135)) = true :=
  a_check_in_eight_runs_is_a_check_of_all _ 64 on_all_states_the_classes_at_mark_3_hold_0 on_all_states_the_classes_at_mark_3_hold_1 on_all_states_the_classes_at_mark_3_hold_2 on_all_states_the_classes_at_mark_3_hold_3 on_all_states_the_classes_at_mark_3_hold_4 on_all_states_the_classes_at_mark_3_hold_5 on_all_states_the_classes_at_mark_3_hold_6 on_all_states_the_classes_at_mark_3_hold_7

theorem on_all_states_every_class_at_mark_3_is_met : (List.range 135).all (fun i =>
    decide (repsrawmark3.getD i 0 < 512) && look clsrawmark3 (repsrawmark3.getD i 0) == i) = true := by
  decide +kernel

end APFSib.E4Ring
