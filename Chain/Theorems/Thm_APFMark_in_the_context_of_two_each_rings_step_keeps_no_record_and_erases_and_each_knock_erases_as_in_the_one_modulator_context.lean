/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFMark_in_the_context_of_two_each_rings_step_keeps_no_record_and_erases_and_each_knock_erases_as_in_the_one_modulator_context
title: Sib's check of the ruling of 2026-11-18 carried to the world of record's context of two modulators: a step of either ring changes no place's side, so keeps no record, and takes two states with different profiles to states with one; each knock takes two states with different profiles to states with one
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 07:53 Pacific: "Sibs found an issue - check the mailbox". Sib's
 MSG_143 (07:48): "please also check the context of two: each knock there is a feed-back and four steps of a ring, so
 I expect the same, but I have not typed it." Her file of 07:48 (the one-modulator context), whose statements this
 file carries to the context of two. The ruling of 2026-11-18 14:37 HST as the pull-back seat typed it
 (NoFreeWordErases, pass 127), as her note reads it. This seat's pass 210 (each place's part) and pass 272 (row 91).
status: Theorems about the SUPPLIED world of marks in word form, in the context of two. No declared input is used.
statement: in words. In the context of two modulators (two places, each with its cell inside its mark and eight ring
 cells off the list); a state's profile is fixed by the values of all its cells:
 1. A step of the first ring changes the side of neither place, so it keeps no record; it takes the state with
    only its seventh ring cell marked, and the state with its sixth and seventh marked, to states with one profile,
    though the two had different profiles. The same for the second ring, at its own cells.
 2. The knock of the first place takes the state with nothing drawn, and the state with only its last ring cell
    marked, to states with one profile, though the two had different profiles. The same for the knock of the second
    place.
 SO, in words: in the world of record's own context of two the ring steps are processes that keep no record and
 erase, and each knock erases; as on file each knock keeps its place's record (row 91), so the ruling asks nothing
 of the knocks there.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. The values of the computed states
 are found in the kernel by decide. This rules nothing.
-/
import Theorems.Thm_APFMark_in_the_context_of_two_each_places_feed_back_and_knock_keep_exactly_that_places_record_so_the_coupled_step_keeps_exactly_the_two_marks_records_and_none_of_the_grid

set_option autoImplicit false
namespace APFMark.ErasingOfTwo

open LawsOfForm APFMark.Words
open APFMark.Inside (Wire runWire sideAt modulator twoModulators knockFirst knockSecond firstOf secondOf
  firstRingWire secondRingWire firstCellIn secondCellIn ringWireIn cellIn)

/-! ## 1. The two rings -/

theorem a_step_of_the_first_ring_changes_the_side_of_neither_place (z : APFMark.Inside.St twoModulators) (i : Fin 2) :
    sideAt twoModulators.dims twoModulators.content i
        (runWire twoModulators.dims (firstRingWire firstCellIn) z) =
      sideAt twoModulators.dims twoModulators.content i z := by
  have h := APFMark.Wired.a_step_of_the_first_ring_runs_the_first_part_and_leaves_the_second z
  fin_cases i
  · show sideAt twoModulators.dims twoModulators.content 0 _ = sideAt twoModulators.dims twoModulators.content 0 z
    rw [APFMark.KeptOfTwo.the_side_of_the_first_place_is_the_side_of_the_first_part,
      APFMark.KeptOfTwo.the_side_of_the_first_place_is_the_side_of_the_first_part, h.1]
    rfl
  · show sideAt twoModulators.dims twoModulators.content 1 _ = sideAt twoModulators.dims twoModulators.content 1 z
    rw [APFMark.KeptOfTwo.the_side_of_the_second_place_is_the_side_of_the_second_part,
      APFMark.KeptOfTwo.the_side_of_the_second_place_is_the_side_of_the_second_part, h.2]

theorem a_step_of_the_second_ring_changes_the_side_of_neither_place (z : APFMark.Inside.St twoModulators) (i : Fin 2) :
    sideAt twoModulators.dims twoModulators.content i
        (runWire twoModulators.dims (secondRingWire secondCellIn) z) =
      sideAt twoModulators.dims twoModulators.content i z := by
  have h := APFMark.Wired.a_step_of_the_second_ring_runs_the_second_part_and_leaves_the_first z
  fin_cases i
  · show sideAt twoModulators.dims twoModulators.content 0 _ = sideAt twoModulators.dims twoModulators.content 0 z
    rw [APFMark.KeptOfTwo.the_side_of_the_first_place_is_the_side_of_the_first_part,
      APFMark.KeptOfTwo.the_side_of_the_first_place_is_the_side_of_the_first_part, h.2]
  · show sideAt twoModulators.dims twoModulators.content 1 _ = sideAt twoModulators.dims twoModulators.content 1 z
    rw [APFMark.KeptOfTwo.the_side_of_the_second_place_is_the_side_of_the_second_part,
      APFMark.KeptOfTwo.the_side_of_the_second_place_is_the_side_of_the_second_part, h.1]
    rfl

theorem a_step_of_either_ring_keeps_no_record :
    keptFrag twoModulators twoModulators twoModulators (Fr.wire twoModulators (firstRingWire firstCellIn)) = ∅ ∧
      keptFrag twoModulators twoModulators twoModulators (Fr.wire twoModulators (secondRingWire secondCellIn)) = ∅ := by
  constructor
  · ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    obtain ⟨z, hz⟩ := (what_a_wire_keeps twoModulators (firstRingWire firstCellIn) i).mp hi
    exact hz (a_step_of_the_first_ring_changes_the_side_of_neither_place z i)
  · ext i
    simp only [Finset.notMem_empty, iff_false]
    intro hi
    obtain ⟨z, hz⟩ := (what_a_wire_keeps twoModulators (secondRingWire secondCellIn) i).mp hi
    exact hz (a_step_of_the_second_ring_changes_the_side_of_neither_place z i)

theorem a_step_of_the_first_ring_takes_two_states_with_different_profiles_to_states_with_one :
    InClass twoModulators ((fun _ => Form.blank, fun j => if j = 7 then marked else Form.blank) :
        APFMark.Inside.St twoModulators) ≠
      InClass twoModulators ((fun _ => Form.blank, fun j => if j = 6 ∨ j = 7 then marked else Form.blank) :
        APFMark.Inside.St twoModulators) ∧
    InClass twoModulators (runWire twoModulators.dims (firstRingWire firstCellIn)
        ((fun _ => Form.blank, fun j => if j = 7 then marked else Form.blank) : APFMark.Inside.St twoModulators)) =
      InClass twoModulators (runWire twoModulators.dims (firstRingWire firstCellIn)
        ((fun _ => Form.blank, fun j => if j = 6 ∨ j = 7 then marked else Form.blank) : APFMark.Inside.St twoModulators)) := by
  constructor
  · intro h
    have h2 :=
      ((two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell twoModulators _ _).mp h).2 6
    exact absurd h2 (by decide)
  · rw [two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell]
    exact ⟨by decide, by decide⟩

theorem a_step_of_the_second_ring_takes_two_states_with_different_profiles_to_states_with_one :
    InClass twoModulators ((fun _ => Form.blank, fun j => if j = 16 then marked else Form.blank) :
        APFMark.Inside.St twoModulators) ≠
      InClass twoModulators ((fun _ => Form.blank, fun j => if j = 15 ∨ j = 16 then marked else Form.blank) :
        APFMark.Inside.St twoModulators) ∧
    InClass twoModulators (runWire twoModulators.dims (secondRingWire secondCellIn)
        ((fun _ => Form.blank, fun j => if j = 16 then marked else Form.blank) : APFMark.Inside.St twoModulators)) =
      InClass twoModulators (runWire twoModulators.dims (secondRingWire secondCellIn)
        ((fun _ => Form.blank, fun j => if j = 15 ∨ j = 16 then marked else Form.blank) : APFMark.Inside.St twoModulators)) := by
  constructor
  · intro h
    have h2 :=
      ((two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell twoModulators _ _).mp h).2 15
    exact absurd h2 (by decide)
  · rw [two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell]
    exact ⟨by decide, by decide⟩

/-! ## 2. The two knocks -/

theorem the_knock_of_the_first_place_takes_two_states_with_different_profiles_to_states_with_one :
    InClass twoModulators ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St twoModulators) ≠
      InClass twoModulators ((fun _ => Form.blank, fun j => if j = 8 then marked else Form.blank) :
        APFMark.Inside.St twoModulators) ∧
    InClass twoModulators (knockFirst ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St twoModulators)) =
      InClass twoModulators (knockFirst ((fun _ => Form.blank, fun j => if j = 8 then marked else Form.blank) :
        APFMark.Inside.St twoModulators)) := by
  constructor
  · intro h
    have h2 :=
      ((two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell twoModulators _ _).mp h).2 8
    exact absurd h2 (by decide)
  · rw [two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell]
    exact ⟨by decide, by decide⟩

theorem the_knock_of_the_second_place_takes_two_states_with_different_profiles_to_states_with_one :
    InClass twoModulators ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St twoModulators) ≠
      InClass twoModulators ((fun _ => Form.blank, fun j => if j = 17 then marked else Form.blank) :
        APFMark.Inside.St twoModulators) ∧
    InClass twoModulators (knockSecond ((fun _ => Form.blank, fun _ => Form.blank) : APFMark.Inside.St twoModulators)) =
      InClass twoModulators (knockSecond ((fun _ => Form.blank, fun j => if j = 17 then marked else Form.blank) :
        APFMark.Inside.St twoModulators)) := by
  constructor
  · intro h
    have h2 :=
      ((two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell twoModulators _ _).mp h).2 17
    exact absurd h2 (by decide)
  · rw [two_states_have_the_same_profile_exactly_when_they_agree_in_value_at_every_cell]
    exact ⟨by decide, by decide⟩

end APFMark.ErasingOfTwo
