/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-05; not gated, not reviewed)
name: APFSib_with_the_outputs_on_the_list_a_step_of_the_first_ring_draws_nothing_holds_no_side_and_takes_two_states_that_differ_in_an_outputs_distinction_to_two_alike_in_every_cell
title: With the two modulators' four outputs on the list, a step of the first ring draws nothing, holds no
 side, and takes two states that differ in the first output's distinction to two that are alike in value at
 every cell; so under a rule that bills a wire only the places it draws, or only the sides it holds, the step
 keeps no record and erases a distinction, while under the rule on file it keeps that output's record
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 00:04 Pacific: "He replied", after this seat's
 next step of 2026-12-04 23:32: to type whichever way the builder takes the rule for wires. The builder's MSG
 074 and NOTE of pass 384 (23:55 and 23:53), in full: his choice (b) of 2026-11-26, a wire keeps the record
 of each place whose side it can change, is to give way to: a wire keeps a place's record exactly when it
 draws that place, by leaving a mark at the place's own cell. Not typed by him yet.
 ON FILE BEFORE THIS, AND NOT NAMED IN THIS SEAT'S PAGE OF 2026-12-04 23:32 OR IN THE BUILDER'S NOTE.
 (i) Way (a) of 2026-11-28: a wire keeps only the places whose side it holds. The builder's pass 271 (row
 90): under it a knock keeps no record. This seat's file of the same day: a knock and the feed-back leave
 every place's own cell as it is, so neither draws a record; and under way (a) a knock would keep no record
 and erase. (ii) The author, 2026-11-28 11:26 Pacific (R3 and R4, this seat's ruling record of 11:28):
 sentence 11 of B06 is read narrow; "Way (a) is held"; and in the ruling of 2026-11-18 14:37 HST (a process
 that keeps no record erases nothing held) "held" is the distinctions. (iii) Call 56, taken as advised at
 17:04 that day: way (a) stays out of the revision; it is not ripe; it needs the tightened world made of
 record and row 85's coupled step rebuilt on knocks that erase nothing. (iv) FOUNDATION_INPUTS revision
 2026-11-28.1, history, held_for_the_next_revision, status HELD_FOR_THE_AUTHOR: "Way (a) (call 56)."
 (v) The typed form of the ruling of 2026-11-18 as R4 reads it (the builder's pass 275, row 100): a closed
 word that keeps no record takes no two states that differ in a distinction to two that agree in it.
 Definitions: this seat's context of 2026-12-04 (the outputs on the list). Used as lemmas: its row 395.
status: PROVED, of SUPPLIED data: the builder's world of marks with anything inside, and this seat's context
 in it. No rule for what a wire keeps is defined here: statements 5 to 7 are said of any rule that meets a
 stated condition. Nothing is derived from the six inputs.
statement: in words. The two states: nothing at any own cell; off the list, the second and the sixth cell
 marked (cells 1 and 5); and in the second state the first output's cell (cell 4) marked as well.
 1. The two states differ in the first output's distinction and agree in the other five.
 2. After one step of the first ring they agree in value at every cell, on the list and off it.
 3. So after the step they agree in every one of the six sides.
 4. The step holds no side: for each of the six places there are two states from which it leaves that
    place's side different.
 5. Under any rule that bills a wire a place only where the wire changes that place's own cell (so any rule
    that bills only the places a wire draws), the step keeps no record.
 6. Under any rule that bills a wire a place only where the wire holds that place's side, which is way (a)
    of 2026-11-28, the step keeps no record.
 7. So under either rule the step is a wire that keeps no record and takes two states that differ in a
    distinction to two that agree in every distinction.
 8. Under the rule on file it keeps the first output's record (row 395, statement 11).
 9. In the builder's context underneath, where no place reads an output, the same two states agree in every
    side to begin with.
 10. Of two states that a step of the first ring leaves as they are, the step merges nothing.
note: What it shows. With the outputs on the list, a rule that bills only what a wire draws makes a step of
 Spencer-Brown's ring, as typed, a process that keeps no record and erases a distinction. That is against
 the ruling of 2026-11-18 as the author read it on 2026-11-28 (R4), in the form of row 100. Under the rule on
 file the step keeps the output's record, so that ruling asks nothing of it. In the builder's own context
 the same step erases no distinction (statement 9): it is the listing that makes the output a distinction.
 WHAT IT DOES NOT SHOW. The two states are not settled states of the ring, and statement 10 says the step
 merges nothing among states it leaves as they are. A knock is not typed in this context; whether a knock
 from settled states erases an output's distinction is not checked here (on file for the builder's context:
 with the ring settled a knock is the carrier's quarter turn). Rings that erase nothing (this seat,
 2026-11-28) are not tried with the outputs listed. Which gives way, the rule, the listing, the ring as
 typed, or the reading of the ruling, is not this file's to say. What a wire keeps is the builder's
 definition and is not changed here. No lane. No claim that the transfer is forced, that the carrier gap is
 closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_with_two_modulators_four_outputs_on_the_list_in_the_world_of_marks_each_is_party_to_its_own_record_and_no_other_so_K1s_score_is_one_cost_times_one_by_the_worlds_supplied_clause

set_option autoImplicit false

namespace APFSib.TheRingsStepWithTheOutputsListed

open LawsOfForm APFMark.Inside APFSib.OutputsOnTheList APFSib.TheOutputsOnTheList

/-- **1. The two states differ in the first output's distinction and agree in the other five.** -/
theorem the_two_states_differ_in_the_first_outputs_distinction_and_agree_in_the_other_five :
    ∀ i : Fin 6,
      (sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
          ((fun _ => Form.blank, fun j => if j.val = 1 ∨ j.val = 5 then marked else Form.blank) :
            APFMark.Listed.St (5, 17)) =
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
          ((fun _ => Form.blank,
            fun j => if j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then marked else Form.blank) :
            APFMark.Listed.St (5, 17))) ↔ i ≠ 2 := by
  decide

/-- **2. After one step of the first ring they agree in value at every cell, on the list and off it.** -/
theorem after_one_step_of_the_first_ring_the_two_states_agree_in_value_at_every_cell :
    (∀ k : Fin 6,
        value ((runWire (5, 17) firstRingStepListed
          ((fun _ => Form.blank, fun j => if j.val = 1 ∨ j.val = 5 then marked else Form.blank) :
            APFMark.Listed.St (5, 17))).1 k) =
          value ((runWire (5, 17) firstRingStepListed
            ((fun _ => Form.blank,
              fun j => if j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then marked else Form.blank) :
              APFMark.Listed.St (5, 17))).1 k)) ∧
      ∀ l : Fin 18,
        value ((runWire (5, 17) firstRingStepListed
          ((fun _ => Form.blank, fun j => if j.val = 1 ∨ j.val = 5 then marked else Form.blank) :
            APFMark.Listed.St (5, 17))).2 l) =
          value ((runWire (5, 17) firstRingStepListed
            ((fun _ => Form.blank,
              fun j => if j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then marked else Form.blank) :
              APFMark.Listed.St (5, 17))).2 l) := by
  decide

/-- **3. So after the step they agree in every one of the six sides.** -/
theorem so_after_the_step_the_two_states_agree_in_every_side :
    ∀ i : Fin 6,
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
          (runWire (5, 17) firstRingStepListed
            ((fun _ => Form.blank, fun j => if j.val = 1 ∨ j.val = 5 then marked else Form.blank) :
              APFMark.Listed.St (5, 17))) =
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
          (runWire (5, 17) firstRingStepListed
            ((fun _ => Form.blank,
              fun j => if j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then marked else Form.blank) :
              APFMark.Listed.St (5, 17))) := by
  decide

/-- **4. The step holds no side: from the state with nothing drawn and from the state with every cell off the
list marked, it leaves each of the six sides different.** -/
theorem the_step_of_the_first_ring_holds_the_side_of_no_place :
    ∀ i : Fin 6,
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
          (runWire (5, 17) firstRingStepListed
            ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Listed.St (5, 17))) ≠
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
          (runWire (5, 17) firstRingStepListed
            ((fun _ => Form.blank, fun _ => marked) : APFMark.Listed.St (5, 17))) := by
  decide

/-- **5. Under any rule that bills a wire a place only where the wire changes that place's own cell, the step
keeps no record.** A rule that bills only the places a wire draws is such a rule. -/
theorem under_any_rule_that_bills_a_place_only_where_the_wire_changes_its_own_cell_the_step_keeps_no_record
    (kept : Wire (5, 17) → Set (Fin 6))
    (hrule : ∀ w i, i ∈ kept w →
      ∃ z : APFMark.Listed.St (5, 17), value ((runWire (5, 17) w z).1 i) ≠ value (z.1 i)) :
    kept firstRingStepListed = ∅ := by
  ext i
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hi
  obtain ⟨z, hz⟩ := hrule firstRingStepListed i hi
  exact hz (by
    rw [(the_first_rings_step_as_a_wire_of_this_context_is_the_builders_step_underneath_and_leaves_every_own_cell
      z).2])

/-- **6. Under any rule that bills a wire a place only where the wire holds that place's side (way (a) of
2026-11-28), the step keeps no record.** -/
theorem under_any_rule_that_bills_a_place_only_where_the_wire_holds_its_side_the_step_keeps_no_record
    (kept : Wire (5, 17) → Set (Fin 6))
    (hrule : ∀ w i, i ∈ kept w → ∀ z z' : APFMark.Listed.St (5, 17),
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
          (runWire (5, 17) w z) =
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
          (runWire (5, 17) w z')) :
    kept firstRingStepListed = ∅ := by
  ext i
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hi
  exact the_step_of_the_first_ring_holds_the_side_of_no_place i (hrule firstRingStepListed i hi _ _)

/-- **7. So under either rule the step is a wire that keeps no record and takes two states that differ in a
distinction to two that agree in every distinction.** -/
theorem so_under_either_rule_the_step_keeps_no_record_and_erases_a_distinction
    (kept : Wire (5, 17) → Set (Fin 6))
    (hrule : (∀ w i, i ∈ kept w →
        ∃ z : APFMark.Listed.St (5, 17), value ((runWire (5, 17) w z).1 i) ≠ value (z.1 i)) ∨
      (∀ w i, i ∈ kept w → ∀ z z' : APFMark.Listed.St (5, 17),
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
            (runWire (5, 17) w z) =
          sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
            (runWire (5, 17) w z'))) :
    kept firstRingStepListed = ∅ ∧
      ∃ z z' : APFMark.Listed.St (5, 17),
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6) z ≠
            sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content (2 : Fin 6) z' ∧
          ∀ i : Fin 6,
            sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
                (runWire (5, 17) firstRingStepListed z) =
              sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
                (runWire (5, 17) firstRingStepListed z') := by
  refine ⟨?_, _, _, ?_, so_after_the_step_the_two_states_agree_in_every_side⟩
  · rcases hrule with h | h
    · exact
        under_any_rule_that_bills_a_place_only_where_the_wire_changes_its_own_cell_the_step_keeps_no_record
          kept h
    · exact
        under_any_rule_that_bills_a_place_only_where_the_wire_holds_its_side_the_step_keeps_no_record
          kept h
  · exact fun h =>
      ((the_two_states_differ_in_the_first_outputs_distinction_and_agree_in_the_other_five 2).mp h) rfl

/-- **8. Under the rule on file it keeps the first output's record** (row 395, statement 11). -/
theorem under_the_rule_on_file_the_step_keeps_the_first_outputs_record :
    (2 : Fin 6) ∈ APFMark.Words.keptFrag twoModulatorsWithOutputsListed twoModulatorsWithOutputsListed
      twoModulatorsWithOutputsListed
      (APFMark.Words.Fr.wire twoModulatorsWithOutputsListed firstRingStepListed) :=
  yet_it_can_change_the_side_of_the_first_outputs_place_so_in_the_world_in_word_form_it_keeps_that_outputs_record.2

/-- **9. In the builder's context underneath, where no place reads an output, the same two states agree in
every side to begin with.** -/
theorem in_the_builders_context_underneath_the_two_states_agree_in_every_side_to_begin_with :
    ∀ i : Fin 2,
      sideAt twoModulators.dims twoModulators.content i
          (underneath ((fun _ => Form.blank, fun j => if j.val = 1 ∨ j.val = 5 then marked else Form.blank) :
            APFMark.Listed.St (5, 17))) =
        sideAt twoModulators.dims twoModulators.content i
          (underneath ((fun _ => Form.blank,
            fun j => if j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then marked else Form.blank) :
            APFMark.Listed.St (5, 17))) := by
  decide

/-- **10. Of two states that a step of the first ring leaves as they are, the step merges nothing.** -/
theorem of_two_states_the_step_leaves_as_they_are_it_merges_nothing
    (z z' : APFMark.Listed.St (5, 17)) (hz : runWire (5, 17) firstRingStepListed z = z)
    (hz' : runWire (5, 17) firstRingStepListed z' = z') (i : Fin 6) :
    sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
          (runWire (5, 17) firstRingStepListed z) =
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i
          (runWire (5, 17) firstRingStepListed z') ↔
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i z =
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i z' := by
  rw [hz, hz']

end APFSib.TheRingsStepWithTheOutputsListed
