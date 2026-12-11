/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFMark_a_knock_from_nothing_turns_its_places_side_and_holds_the_side_of_no_place_so_a_wire_that_kept_only_the_sides_it_holds_would_let_a_knock_change_a_distinction_unbilled
title: The check asked of Sib's way (a): in the modulator's context a knock from the state with nothing drawn turns the side of place 0, and at each place the side a knock leaves differs between two states, so a knock holds the side of no place; the same of each knock in the world of record's context of two modulators, whose two knocks make the coupled step's marks half; if a wire kept only the places whose side it holds, a knock would keep no record and still change a distinction of the domain
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 06:53 Pacific: "Proceed". This seat's MSG_136 (06:32): "In a word
 where a wire holds a place and a knock then turns that same place, the knock would change a recorded side ... I can
 run that check over the words parts 1 and 41 use". Sib's MSG_134 (06:19) and her E-S2 note, section 3, way (a):
 a wire keeps each place whose side it holds. The fidelity audit of 2026-11-26, sentence 11 of B06 as typed (no
 closed word that keeps no record changes any distinction of B06's domain), certified under call 13. This seat's
 files: the knock as one wire (pass 209) and, held by its record, the side stays marked through the knocks.
status: Theorems about the SUPPLIED world of marks with wires as its processes. Way (a) is not typed as a
 definition here; the consequence for it is in words, from the statements below.
statement: in words.
 1. From the state with nothing drawn, a knock turns the side of place 0, and a second knock turns it back.
 2. At each place of the modulator's context (it has one) the side a knock leaves from the state with nothing drawn differs
    from the side it leaves from the state after one knock. So a knock holds the side of no place.
 3. The side of place 0 is a distinction of the context's domain.
 4. Held by its record (the place's own cell drawn), the side stays as it is through a knock (pass 209, restated).
 5. In the world of record's context of two modulators: from the state with nothing drawn, the coupled step's two
    knocks turn the sides of both places; each knock holds the side of neither place; both sides are distinctions
    of the domain; and each knock is one wire (pass 210's, restated).
 SO, in words: under way (a) a knock keeps no record, by 2 and 5, and is a closed word that changes a distinction of
 the domain, by 1, 3 and 5. The coupled step would then keep no record either, since it keeps no record of the grid. That is against sentence 11 as certified. It agrees with "changes no side whose record is
 drawn", by 4.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. Nothing here changes what a
 wire keeps on file (the sides it can change).
-/
import Theorems.Thm_APFMark_wires_compose_so_a_knock_is_one_process_of_the_context_it_changes_what_can_follow_changes_no_side_under_a_kept_record_and_is_the_carriers_quarter_turn
import Theorems.Thm_APFMark_two_modulators_in_one_context_each_places_part_runs_as_the_one_modulator_context_the_two_knocks_commute_and_the_carriers_records_see_only_the_difference_of_the_two_counts

set_option autoImplicit false
namespace APFMark.KnockCheck

open LawsOfForm
open APFMark.Inside (Wire runWire sideAt knockWire knockIn cellIn modulator Delta St twoModulators knockFirst
  knockSecond knockFirstWire knockSecondWire)

theorem from_nothing_a_knock_turns_the_side_of_place_zero_and_a_second_knock_turns_it_back :
    sideAt modulator.dims modulator.content 0
        ((fun _ => Form.blank, fun _ => Form.blank) : St modulator) = true ∧
    sideAt modulator.dims modulator.content 0
        (knockIn cellIn ((fun _ => Form.blank, fun _ => Form.blank) : St modulator)) = false ∧
    sideAt modulator.dims modulator.content 0
        (knockIn cellIn (knockIn cellIn ((fun _ => Form.blank, fun _ => Form.blank) : St modulator))) = true := by
  decide

theorem a_knock_holds_the_side_of_no_place (i : Fin (modulator.dims.1 + 1)) :
    sideAt modulator.dims modulator.content i
        (knockIn cellIn ((fun _ => Form.blank, fun _ => Form.blank) : St modulator)) ≠
      sideAt modulator.dims modulator.content i
        (knockIn cellIn (knockIn cellIn ((fun _ => Form.blank, fun _ => Form.blank) : St modulator))) := by
  fin_cases i
  decide

theorem the_side_of_place_zero_is_a_distinction_of_the_domain :
    Delta modulator (sideAt modulator.dims modulator.content 0) := ⟨0, rfl⟩

theorem held_by_its_record_the_side_stays_as_it_is_through_a_knock (z : St modulator)
    (hk : value (z.1 0) = true) :
    sideAt modulator.dims modulator.content 0 (knockIn cellIn z) =
      sideAt modulator.dims modulator.content 0 z :=
  (APFMark.Inside.held_by_its_record_the_side_stays_marked_through_the_knocks cellIn z hk 1).trans
    (APFMark.Inside.held_by_its_record_the_side_stays_marked_through_the_knocks cellIn z hk 0).symm

theorem a_knock_is_one_wire_of_the_context (z : St modulator) :
    runWire modulator.dims (knockWire cellIn) z = knockIn cellIn z :=
  APFMark.Wired.a_knock_is_one_wire cellIn z

/-! ## The world of record's context of two modulators -/

theorem in_the_context_of_two_from_nothing_the_two_knocks_turn_the_sides_of_both_places :
    sideAt twoModulators.dims twoModulators.content 0
        ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators) = true ∧
    sideAt twoModulators.dims twoModulators.content 1
        ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators) = true ∧
    sideAt twoModulators.dims twoModulators.content 0
        (knockFirst (knockSecond ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators))) = false ∧
    sideAt twoModulators.dims twoModulators.content 1
        (knockFirst (knockSecond ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators))) = false := by
  decide

theorem in_the_context_of_two_each_knock_holds_the_side_of_neither_place :
    sideAt twoModulators.dims twoModulators.content 0
        (knockFirst ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators)) ≠
      sideAt twoModulators.dims twoModulators.content 0
        (knockFirst (knockFirst ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators))) ∧
    sideAt twoModulators.dims twoModulators.content 1
        (knockFirst ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators)) ≠
      sideAt twoModulators.dims twoModulators.content 1
        (knockFirst (knockSecond ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators))) ∧
    sideAt twoModulators.dims twoModulators.content 1
        (knockSecond ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators)) ≠
      sideAt twoModulators.dims twoModulators.content 1
        (knockSecond (knockSecond ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators))) ∧
    sideAt twoModulators.dims twoModulators.content 0
        (knockSecond ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators)) ≠
      sideAt twoModulators.dims twoModulators.content 0
        (knockSecond (knockFirst ((fun _ => Form.blank, fun _ => Form.blank) : St twoModulators))) := by
  decide

theorem in_the_context_of_two_the_sides_of_both_places_are_distinctions_of_the_domain :
    Delta twoModulators (sideAt twoModulators.dims twoModulators.content 0) ∧
      Delta twoModulators (sideAt twoModulators.dims twoModulators.content 1) :=
  ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩

theorem in_the_context_of_two_each_knock_is_one_wire (z : St twoModulators) :
    runWire twoModulators.dims knockFirstWire z = knockFirst z ∧
      runWire twoModulators.dims knockSecondWire z = knockSecond z :=
  APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two z

end APFMark.KnockCheck
