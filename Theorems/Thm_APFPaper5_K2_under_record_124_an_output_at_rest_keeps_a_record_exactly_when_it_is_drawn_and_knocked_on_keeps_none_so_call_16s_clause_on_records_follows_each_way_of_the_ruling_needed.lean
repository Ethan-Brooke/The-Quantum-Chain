/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-06; not gated, not reviewed)
name: APFPaper5_K2_under_record_124_an_output_at_rest_keeps_a_record_exactly_when_it_is_drawn_and_knocked_on_keeps_none_so_call_16s_clause_on_records_follows_each_way_of_the_ruling_needed
title: Under record 124 an output at rest keeps a record exactly when it is drawn, and knocked on it keeps
 none; so call 16's clause on records follows. Each way of the ruling is needed
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-06 10:48 Pacific: "i rule that a kept record is a
 mark that stays drawn and that that a mark that stays drawn is also a kept record" (record 124), typed as
 KeepsRecord. Call 16 (record 112, 4 December 22:31): each output of a modulator has a record of its own, kept
 when it is drawn and not while it is only held. Sib's row 455 (two seats), statements 6, 11, 12 and 13, and
 her page of 10:17, section 2, which read call 16's clause off them with the installed sentence read both ways.
 Said of the archive's eightStep, settle and sampledTrace, which are E4 of Laws of Form (row 451, two seats).
status: PROVED. One definition file is added (record 124 typed). The two outputs are markers 3 and 7. "At rest"
 is a settled state with its input left alone; "knocked on" is the builder's sampled run of 25 November, as
 row 455 statement 12 has it. Nothing is derived from the six inputs.
statement: in words.
 0. Record 124 as typed reads both ways.
 1. At rest, a mark of the ring keeps a record exactly when it is drawn.
 2. Knocked on, each output keeps no record.
 3. At rest, each output keeps a record with the other keeping one or not: every pair occurs.
 4. For any reading of "keeps a record": if a mark that stays drawn keeps one, then at rest a drawn mark of
    the ring keeps one.
 5. For any reading of "keeps a record": if a kept record stays drawn, then knocked on neither output keeps one.
 6. Control. "Keeps no record ever" meets the first way of record 124, and a drawn output at rest keeps none
    under it. So the second way is needed for "kept when drawn".
 7. Control. "Keeps a record always" meets the second way of record 124, and every knocked trace keeps one
    under it. So the first way is needed for "not kept while held".
note: What it shows. Call 16's clause on records, "kept when it is drawn and not while it is only held", is a
 theorem of the modulator under record 124: at rest an output stays as it is, so a drawn one stays drawn and
 keeps a record (1); knocked on, it re-enters, does not stay drawn, and keeps none (2); and the two outputs
 keep records independently (3). The second way of the ruling gives "kept when drawn" (4), the first gives
 "not kept while held" (5), and neither alone gives both (6, 7). What it does not show. That an output's
 record is the record B06 and ruling B speak of: the one-number end's premises are typed on records with
 costs, and that the record kept here is such a record is by reading, not typed. The cost of a record: B06's,
 not this ruling's. That a knock finds the ring at rest. That call 16 leaves the count: the end that stands on
 it is not restated here. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper5_K2_AKeptRecordIsAMarkThatStaysDrawnAndAMarkThatStaysDrawnIsAKeptRecord
import Theorems.Thm_APFSib_which_marks_of_Spencer_Browns_ring_take_every_pair_of_sides_at_rest_the_two_outputs_or_the_input_up_to_turning_over_at_rest_is_settled_in_any_order_and_a_knocked_output_re_enters

set_option autoImplicit false

namespace APFPaper5.K2.UnderRecord124

open LawsOfForm
open APFPaper5.K2.KeptRecord
open APFSib.WhichMarksAtRest

/-- **0. Record 124 as typed reads both ways.** -/
theorem record_124_as_typed_reads_both_ways :
    (∀ f : Nat → Bool, KeepsRecord f → StaysDrawn f) ∧ (∀ f : Nat → Bool, StaysDrawn f → KeepsRecord f) :=
  ⟨fun _ h => h, fun _ h => h⟩

/-- **1. At rest, a mark of the ring keeps a record exactly when it is drawn.** -/
theorem at_rest_a_mark_of_the_ring_keeps_a_record_exactly_when_it_is_drawn (a : Bool) (s : Fin 8 → Bool)
    (hs : eightStep a s = s) (i : Fin 8) :
    KeepsRecord (fun n => settle eightStep a n s i) ↔ s i = true := by
  have h := with_its_input_left_alone_a_settled_ring_stays_as_it_is a s hs
  constructor
  · intro hk
    have h0 : settle eightStep a 0 s i = true := hk 0
    rw [h 0] at h0
    exact h0
  · intro hi n
    show settle eightStep a n s i = true
    rw [h n]
    exact hi

/-- **2. Knocked on, each output keeps no record.** -/
theorem knocked_on_each_output_keeps_no_record (hold : Nat) (hh : 4 ≤ hold) (s : Fin 8 → Bool)
    (hs : eightStep false s = s) :
    ¬ KeepsRecord (fun t => sampledTrace eightStep hold s (2 * t) 3) ∧
      ¬ KeepsRecord (fun t => sampledTrace eightStep hold s (2 * t) 7) := by
  obtain ⟨h3, h7⟩ := knocked_on_each_output_read_once_in_each_whole_wave_is_a_mark_that_re_enters hold hh s hs
  exact ⟨a_mark_that_re_enters_does_not_stay_drawn _ h3, a_mark_that_re_enters_does_not_stay_drawn _ h7⟩

/-- **3. At rest, each output keeps a record with the other keeping one or not: every pair occurs.** -/
theorem at_rest_each_output_keeps_a_record_with_the_other_keeping_one_or_not (x y : Bool) :
    ∃ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s ∧
      (KeepsRecord (fun n => settle eightStep a n s 3) ↔ x = true) ∧
      (KeepsRecord (fun n => settle eightStep a n s 7) ↔ y = true) := by
  obtain ⟨a, s, hs, h3, h7⟩ := markers_3_and_7_take_every_pair_of_sides_on_settled_states x y
  refine ⟨a, s, hs, ?_, ?_⟩
  · rw [at_rest_a_mark_of_the_ring_keeps_a_record_exactly_when_it_is_drawn a s hs 3, h3]
  · rw [at_rest_a_mark_of_the_ring_keeps_a_record_exactly_when_it_is_drawn a s hs 7, h7]

/-- **4. The second way of record 124 gives "kept when drawn".** For any reading of "keeps a record" under
which a mark that stays drawn keeps one, a drawn mark of the ring at rest keeps one. -/
theorem if_a_mark_that_stays_drawn_keeps_a_record_then_at_rest_a_drawn_mark_keeps_one
    (kept : (Nat → Bool) → Prop) (hconv : ∀ f : Nat → Bool, StaysDrawn f → kept f)
    (a : Bool) (s : Fin 8 → Bool) (hs : eightStep a s = s) (i : Fin 8) (hi : s i = true) :
    kept (fun n => settle eightStep a n s i) :=
  hconv _ ((at_rest_a_mark_of_the_ring_keeps_a_record_exactly_when_it_is_drawn a s hs i).2 hi)

/-- **5. The first way of record 124 gives "not kept while held".** For any reading of "keeps a record" under
which a kept record stays drawn, neither output keeps one when knocked on. -/
theorem if_a_kept_record_stays_drawn_then_knocked_on_neither_output_keeps_one
    (kept : (Nat → Bool) → Prop) (hinst : ∀ f : Nat → Bool, kept f → StaysDrawn f)
    (hold : Nat) (hh : 4 ≤ hold) (s : Fin 8 → Bool) (hs : eightStep false s = s) :
    ¬ kept (fun t => sampledTrace eightStep hold s (2 * t) 3) ∧
      ¬ kept (fun t => sampledTrace eightStep hold s (2 * t) 7) := by
  obtain ⟨h3, h7⟩ := knocked_on_each_output_keeps_no_record hold hh s hs
  exact ⟨fun hk => h3 (hinst _ hk), fun hk => h7 (hinst _ hk)⟩

/-- **6. Control: the first way alone does not give "kept when drawn".** Under "keeps no record ever", which
meets the first way, a drawn output at rest keeps none. -/
theorem control_the_first_way_alone_leaves_a_drawn_output_at_rest_with_no_record :
    ∃ kept : (Nat → Bool) → Prop, (∀ f : Nat → Bool, kept f → StaysDrawn f) ∧
      ∃ (a : Bool) (s : Fin 8 → Bool), eightStep a s = s ∧ s 3 = true ∧
        ¬ kept (fun n => settle eightStep a n s 3) := by
  obtain ⟨a, s, hs, h3, _⟩ := markers_3_and_7_take_every_pair_of_sides_on_settled_states true true
  exact ⟨fun _ => False, fun _ h => h.elim, a, s, hs, h3, fun h => h⟩

/-- **7. Control: the second way alone does not give "not kept while held".** Under "keeps a record always",
which meets the second way, every knocked trace keeps one. -/
theorem control_the_second_way_alone_gives_every_knocked_trace_a_record :
    ∃ kept : (Nat → Bool) → Prop, (∀ f : Nat → Bool, StaysDrawn f → kept f) ∧
      ∀ (hold : Nat) (s : Fin 8 → Bool), kept (fun t => sampledTrace eightStep hold s (2 * t) 3) ∧
        kept (fun t => sampledTrace eightStep hold s (2 * t) 7) :=
  ⟨fun _ => True, fun _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩

end APFPaper5.K2.UnderRecord124
