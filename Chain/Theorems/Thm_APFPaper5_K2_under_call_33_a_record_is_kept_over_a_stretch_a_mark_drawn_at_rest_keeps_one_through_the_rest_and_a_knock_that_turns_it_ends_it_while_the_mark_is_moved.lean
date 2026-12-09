/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-06; not gated, not reviewed)
name: APFPaper5_K2_under_call_33_a_record_is_kept_over_a_stretch_a_mark_drawn_at_rest_keeps_one_through_the_rest_and_a_knock_that_turns_it_ends_it_while_the_mark_is_moved
title: Under call 33 a record is kept over a stretch. A mark drawn at rest keeps one through the rest, and a knock
 that turns it ends it, while the mark itself is moved
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 12:12 Pacific: "good, proceed as advised on the open
 calls" (record 125), with call 33 way (b). His question of 12:10, "marks are never ended, they are just moved?",
 and this seat's answer: under a knock nothing is lost, but a mark can be moved turned over. Record 124 typed by
 stretches (the definition file of this pass); row 459 (the whole-run form); Sib's row 455, statements 11 and 12,
 unchanged. Said of the archive's eightStep and settle, E4 of Laws of Form (row 451, two seats).
status: PROVED. One definition file is added (record 124 under call 33). The knock is the input crossed and the
 ring run four steps, as in the builder's sampled run of 25 November (row 455, statement 12).
statement: in words.
 1. The whole-run reading of row 459 is the stretch reading over every stretch.
 2. At rest, a mark of the ring keeps a record over a stretch exactly when it is drawn.
 3. Knocked on, each output keeps a record over no stretch of two steps.
 4. A rest, then a knock. Take the state at rest with the input unmarked in which output 7 is drawn and output 3
    is not. At rest for some steps, then knocked: output 7 keeps a record through the rest, and the knock ends it.
 5. Control. On that same run the whole-run reading finds no record at all.
 6. On that knock the mark is moved, not lost: output 3 after reads output 7 before, turned over, and output 7
    after reads output 3 before.
note: What it shows. Under call 33 a record can be ended: a mark drawn through a rest keeps one there (2, 4), and
 a knock that turns it ends it (4). The whole-run reading of row 459 agrees on runs of all rest or all knocks (1,
 2, 3) and parts from it only on such a mixed run (5). What the knock does to the mark is to move it, turned over
 (6): so the record ends while nothing of the state is lost. By record 114, that knock is charged. What it does not
 show. Any cost. That a knock finds the ring at rest. That the record of (4) is a record with a cost in the sense
 of B06 and ruling B. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K2_UnderCall33AKeptRecordOverAStretchIsAMarkThatStaysDrawnThroughTheStretch
import Theorems.Thm_APFPaper5_K2_under_record_124_an_output_at_rest_keeps_a_record_exactly_when_it_is_drawn_and_knocked_on_keeps_none_so_call_16s_clause_on_records_follows_each_way_of_the_ruling_needed

set_option autoImplicit false

namespace APFPaper5.K2.UnderCall33

open LawsOfForm
open APFPaper5.K2.KeptRecord
open APFPaper5.K2.KeptRecordOnAStretch
open APFSib.WhichMarksAtRest

/-- **1. The whole-run reading is the stretch reading over every stretch.** -/
theorem the_whole_run_reading_is_the_stretch_reading_over_every_stretch (f : Nat → Bool) :
    KeepsRecord f ↔ ∀ b e : Nat, KeepsRecordOn f b e := by
  constructor
  · intro h b e t _ _
    exact h t
  · intro h t
    exact h 0 (t + 1) t (Nat.zero_le t) (Nat.lt_succ_self t)

/-- **2. At rest, a mark of the ring keeps a record over a stretch exactly when it is drawn.** -/
theorem at_rest_a_mark_keeps_a_record_over_a_stretch_exactly_when_it_is_drawn (a : Bool) (s : Fin 8 → Bool)
    (hs : eightStep a s = s) (i : Fin 8) (b e : Nat) (hbe : b < e) :
    KeepsRecordOn (fun n => settle eightStep a n s i) b e ↔ s i = true := by
  have h := with_its_input_left_alone_a_settled_ring_stays_as_it_is a s hs
  constructor
  · intro hk
    have hb : settle eightStep a b s i = true := hk b (Nat.le_refl b) hbe
    rw [h b] at hb
    exact hb
  · intro hi t _ _
    show settle eightStep a t s i = true
    rw [h t]
    exact hi

/-- **3. Knocked on, each output keeps a record over no stretch of two steps.** -/
theorem knocked_on_each_output_keeps_a_record_over_no_stretch_of_two_steps (hold : Nat) (hh : 4 ≤ hold)
    (s : Fin 8 → Bool) (hs : eightStep false s = s) (t : Nat) :
    ¬ KeepsRecordOn (fun t => sampledTrace eightStep hold s (2 * t) 3) t (t + 2) ∧
      ¬ KeepsRecordOn (fun t => sampledTrace eightStep hold s (2 * t) 7) t (t + 2) := by
  obtain ⟨h3, h7⟩ := knocked_on_each_output_read_once_in_each_whole_wave_is_a_mark_that_re_enters hold hh s hs
  have cr : ∀ c : Bool, value (Form.cross (normal c)) = !c := by
    intro c; cases c <;> rfl
  constructor
  · intro hk
    have e0 : sampledTrace eightStep hold s (2 * t) 3 = true := hk t (Nat.le_refl t) (by omega)
    have e1 : sampledTrace eightStep hold s (2 * (t + 1)) 3 = true := hk (t + 1) (by omega) (by omega)
    have r := h3 t
    simp only [cr] at r
    rw [e1, e0] at r
    exact absurd r (by decide)
  · intro hk
    have e0 : sampledTrace eightStep hold s (2 * t) 7 = true := hk t (Nat.le_refl t) (by omega)
    have e1 : sampledTrace eightStep hold s (2 * (t + 1)) 7 = true := hk (t + 1) (by omega) (by omega)
    have r := h7 t
    simp only [cr] at r
    rw [e1, e0] at r
    exact absurd r (by decide)

/-- **4. A rest, then a knock: a record kept through the rest is ended by the knock.** The state at rest with the
input unmarked in which output 7 is drawn and output 3 is not; at rest for `m` steps, then knocked. -/
theorem a_rest_then_a_knock_a_record_kept_through_the_rest_is_ended_by_the_knock :
    eightStep false (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) =
        (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) ∧
      (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 7 = true ∧
      (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 3 = false ∧
      ∀ m : Nat, 0 < m →
        KeepsRecordOn (fun n => if n < m
            then settle eightStep false n (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 7
            else settle eightStep true 4 (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 7) 0 m ∧
        ¬ KeepsRecordOn (fun n => if n < m
            then settle eightStep false n (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 7
            else settle eightStep true 4 (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 7) 0 (m + 1) := by
  have hs : eightStep false (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) =
      (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) := by
    funext i; fin_cases i <;> rfl
  have hrest := with_its_input_left_alone_a_settled_ring_stays_as_it_is false _ hs
  have hknock : settle eightStep true 4 (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 7 = false := by
    decide
  refine ⟨hs, by decide, by decide, fun m hm => ⟨?_, ?_⟩⟩
  · intro t _ ht
    show (if t < m then _ else _) = true
    rw [if_pos ht, hrest t]
    decide
  · intro hk
    have e := hk m (Nat.zero_le m) (Nat.lt_succ_self m)
    have e' : (if m < m
        then settle eightStep false m (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 7
        else settle eightStep true 4 (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 7) = true := e
    rw [if_neg (Nat.lt_irrefl m), hknock] at e'
    exact absurd e' (by decide)

/-- **5. Control: on that same run the whole-run reading finds no record at all.** -/
theorem control_on_that_run_the_whole_run_reading_finds_no_record (m : Nat) :
    ¬ KeepsRecord (fun n => if n < m
        then settle eightStep false n (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 7
        else settle eightStep true 4 (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 7) := by
  intro hk
  have e := (the_whole_run_reading_is_the_stretch_reading_over_every_stretch _).1 hk 0 (m + 1)
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    have e0 := e 0 (Nat.le_refl 0) (Nat.zero_lt_one)
    have hknock : settle eightStep true 4 (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 7 = false := by
      decide
    have e0' : (if 0 < 0
        then settle eightStep false 0 (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 7
        else settle eightStep true 4 (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 7) = true := e0
    rw [if_neg (Nat.lt_irrefl 0), hknock] at e0'
    exact absurd e0' (by decide)
  · exact ((a_rest_then_a_knock_a_record_kept_through_the_rest_is_ended_by_the_knock).2.2.2 m hpos).2 e

/-- **6. On that knock the mark is moved, not lost: output 3 after reads output 7 before, turned over, and output
7 after reads output 3 before.** -/
theorem on_that_knock_the_mark_is_moved_output_3_after_reads_output_7_before_turned_over :
    settle eightStep true 4 (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 3 =
        !((fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 7) ∧
      settle eightStep true 4 (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 7 =
        (fun i : Fin 8 => decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 7)) 3 := by
  decide

end APFPaper5.K2.UnderCall33
