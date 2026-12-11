/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFMark_in_the_context_of_two_each_places_feed_back_and_knock_keep_exactly_that_places_record_so_the_coupled_step_keeps_exactly_the_two_marks_records_and_none_of_the_grid
title: In the world of record's context of two modulators, the side of each place is the side of its part; the feed-back of each place and the knock of each place keep exactly that place's record; so the coupled step keeps exactly the records of the two places of the marks and none of the grid
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 07:12 Pacific: "Proceed". Sib's MSG_139 (07:06): "that the
 feed-back keeps no record but its own place's is by reading the wire. Only 'it keeps its own place's record' is
 typed ... If one of your passes types the feed-back's kept set exactly, please point me to it". Her tee-up of 07:06
 on the held basement wording, way (b), whose narrowed sentence asks that the re-entry keep no record of a
 distinction the occupant keeps. This seat's files: what a wire keeps (the sides it can change; pass 211); the two
 parts of a state of the context of two (pass 210); the joined world and the coupled step's kept records (pass 218).
status: Theorems about the SUPPLIED world of marks in word form and the joined world of record. What a wire keeps is
 as on file: the record of each place whose side it can change. Nothing here changes it.
statement: in words.
 1. In the context of two, the side of the first place at a state is the side of the state's first part as a state
    of the one-modulator context, and the side of the second place is its second part's.
 2. The feed-back of the first place keeps exactly the first place's record, and the feed-back of the second place
    keeps exactly the second's. Each can change its own place's side (from the state with nothing drawn) and leaves
    the other place's side as it is at every state.
 3. The knock of each place, as one wire, keeps exactly that place's record, for the same two reasons.
 4. So in the joined world, at a context whose marks are the context of two, the coupled step keeps exactly the
    records of the two places of the marks, and no record of the grid.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. Whether the occupant keeps either
 place's record is not said here; the held wording's narrowed sentence is read against these kept sets in words.
-/
import Theorems.Thm_APFMark_two_modulators_in_one_context_each_places_part_runs_as_the_one_modulator_context_the_two_knocks_commute_and_the_carriers_records_see_only_the_difference_of_the_two_counts
import Theorems.Thm_APFMark_in_the_world_of_marks_in_word_form_what_can_follow_is_the_foundations_own_class_a_knock_can_follow_every_state_and_bills_one_record_and_a_word_that_keeps_no_record_changes_no_side
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld

set_option autoImplicit false
namespace APFMark.KeptOfTwo

open LawsOfForm
open APFMark.Inside (Wire runWire sideAt feedBack modulator St twoModulators knockFirst knockSecond
  knockFirstWire knockSecondWire firstOf secondOf canChangeSide)

/-! ## 1. The side of each place is the side of its part -/

theorem the_side_of_the_first_place_is_the_side_of_the_first_part (z : St twoModulators) :
    sideAt twoModulators.dims twoModulators.content 0 z =
      sideAt modulator.dims modulator.content 0 (firstOf z) := rfl

theorem the_side_of_the_second_place_is_the_side_of_the_second_part (z : St twoModulators) :
    sideAt twoModulators.dims twoModulators.content 1 z =
      sideAt modulator.dims modulator.content 0 (secondOf z) := rfl

/-! ## 2. The feed-backs -/

theorem the_first_feed_back_leaves_the_second_places_side (z : St twoModulators) :
    sideAt twoModulators.dims twoModulators.content 1
        (runWire twoModulators.dims (feedBack twoModulators 0 0) z) =
      sideAt twoModulators.dims twoModulators.content 1 z := by
  rw [the_side_of_the_second_place_is_the_side_of_the_second_part,
    the_side_of_the_second_place_is_the_side_of_the_second_part,
    (APFMark.Wired.the_first_feed_back_runs_the_first_part_and_leaves_the_second z).2]

theorem the_second_feed_back_leaves_the_first_places_side (z : St twoModulators) :
    sideAt twoModulators.dims twoModulators.content 0
        (runWire twoModulators.dims (feedBack twoModulators 1 9) z) =
      sideAt twoModulators.dims twoModulators.content 0 z := by
  rw [the_side_of_the_first_place_is_the_side_of_the_first_part,
    the_side_of_the_first_place_is_the_side_of_the_first_part,
    (APFMark.Wired.the_second_feed_back_runs_the_second_part_and_leaves_the_first z).2]

theorem from_nothing_each_feed_back_changes_its_own_places_side :
    sideAt twoModulators.dims twoModulators.content 0
        (runWire twoModulators.dims (feedBack twoModulators 0 0)
          ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators)) ≠
      sideAt twoModulators.dims twoModulators.content 0
        ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators) ∧
    sideAt twoModulators.dims twoModulators.content 1
        (runWire twoModulators.dims (feedBack twoModulators 1 9)
          ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators)) ≠
      sideAt twoModulators.dims twoModulators.content 1
        ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators) := by
  decide

theorem each_feed_back_keeps_exactly_its_own_places_record :
    APFMark.Words.keptFrag twoModulators twoModulators twoModulators
        (APFMark.Words.Fr.wire twoModulators (feedBack twoModulators 0 0)) = {0} ∧
      APFMark.Words.keptFrag twoModulators twoModulators twoModulators
        (APFMark.Words.Fr.wire twoModulators (feedBack twoModulators 1 9)) = {1} := by
  constructor
  · ext i
    rw [APFMark.Words.what_a_wire_keeps, Finset.mem_singleton]
    fin_cases i
    · exact ⟨fun _ => rfl, fun _ => ⟨_, from_nothing_each_feed_back_changes_its_own_places_side.1⟩⟩
    · refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
      obtain ⟨z, hz⟩ := h
      exact absurd (the_first_feed_back_leaves_the_second_places_side z) hz
  · ext i
    rw [APFMark.Words.what_a_wire_keeps, Finset.mem_singleton]
    fin_cases i
    · refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
      obtain ⟨z, hz⟩ := h
      exact absurd (the_second_feed_back_leaves_the_first_places_side z) hz
    · exact ⟨fun _ => rfl, fun _ => ⟨_, from_nothing_each_feed_back_changes_its_own_places_side.2⟩⟩

/-! ## 3. The knocks -/

theorem from_nothing_each_knock_changes_its_own_places_side :
    sideAt twoModulators.dims twoModulators.content 0
        (knockFirst ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators)) ≠
      sideAt twoModulators.dims twoModulators.content 0
        ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators) ∧
    sideAt twoModulators.dims twoModulators.content 1
        (knockSecond ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators)) ≠
      sideAt twoModulators.dims twoModulators.content 1
        ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators) := by
  decide

theorem the_first_knock_leaves_the_second_places_side (z : St twoModulators) :
    sideAt twoModulators.dims twoModulators.content 1 (knockFirst z) =
      sideAt twoModulators.dims twoModulators.content 1 z := by
  rw [the_side_of_the_second_place_is_the_side_of_the_second_part,
    the_side_of_the_second_place_is_the_side_of_the_second_part,
    (APFMark.Wired.a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part z).2]

theorem the_second_knock_leaves_the_first_places_side (z : St twoModulators) :
    sideAt twoModulators.dims twoModulators.content 0 (knockSecond z) =
      sideAt twoModulators.dims twoModulators.content 0 z := by
  rw [the_side_of_the_first_place_is_the_side_of_the_first_part,
    the_side_of_the_first_place_is_the_side_of_the_first_part,
    (APFMark.Wired.a_knock_of_the_second_place_is_a_knock_of_its_part_and_leaves_the_other_part z).2]

theorem each_knock_keeps_exactly_its_own_places_record :
    APFMark.Words.keptFrag twoModulators twoModulators twoModulators
        (APFMark.Words.Fr.wire twoModulators knockFirstWire) = {0} ∧
      APFMark.Words.keptFrag twoModulators twoModulators twoModulators
        (APFMark.Words.Fr.wire twoModulators knockSecondWire) = {1} := by
  have w1 : runWire twoModulators.dims knockFirstWire = knockFirst :=
    funext fun z => (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two z).1
  have w2 : runWire twoModulators.dims knockSecondWire = knockSecond :=
    funext fun z => (APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two z).2
  constructor
  · ext i
    rw [APFMark.Words.what_a_wire_keeps, Finset.mem_singleton, w1]
    fin_cases i
    · exact ⟨fun _ => rfl, fun _ => ⟨_, from_nothing_each_knock_changes_its_own_places_side.1⟩⟩
    · refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
      obtain ⟨z, hz⟩ := h
      exact absurd (the_first_knock_leaves_the_second_places_side z) hz
  · ext i
    rw [APFMark.Words.what_a_wire_keeps, Finset.mem_singleton, w2]
    fin_cases i
    · refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
      obtain ⟨z, hz⟩ := h
      exact absurd (the_second_knock_leaves_the_first_places_side z) hz
    · exact ⟨fun _ => rfl, fun _ => ⟨_, from_nothing_each_knock_changes_its_own_places_side.2⟩⟩

/-! ## 4. The coupled step in the joined world -/

theorem the_coupled_step_keeps_exactly_the_two_marks_records (a : APFOne.GCtx) :
    APFOne.keptFrag (a, twoModulators) _ _ (APFOne.Fr.knockBoth a) =
      (({0, 1} : Finset (Fin (twoModulators.dims.1 + 1)))).map (APFOne.inrE (a, twoModulators)) := by
  simp only [APFOne.keptFrag]
  rw [each_knock_keeps_exactly_its_own_places_record.1, each_knock_keeps_exactly_its_own_places_record.2]
  rfl

end APFMark.KeptOfTwo
