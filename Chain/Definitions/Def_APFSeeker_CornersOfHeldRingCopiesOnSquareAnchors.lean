/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_CornersOfHeldRingCopiesOnSquareAnchors
title: The two held bits identify the corners of supplied even square anchors
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in CircuitPlaces139; Builder pass 608, section 3.
statement: The two held bits identify the corners of supplied even square anchors. The native knock orders them.
-/
import Definitions.Def_APFOne_TheTilingUnderHASquareOfTheGridByItsLowerLeftCornerACornerTheGridsTurnsAndMovesOnPlacesAndSquaresKAndHAndTheTubeArray
import Theorems.Thm_APFOccupant_a_held_rings_own_distinctions_are_two_its_four_held_states_are_told_apart_by_marks_3_and_7_and_by_no_one_mark
import Theorems.Thm_APFOne_the_family_on_Spencer_Browns_ring_a_held_ring_knocked_turns_its_outputs_a_quarter_and_the_chains_ends_at_a_place_and_at_the_field_hold_on_the_ring

set_option autoImplicit false

namespace Seeker.CircuitPlaces139

open APFPaper5.K1.SideAndRing APFOccupant.HeldRing APFOne.TilingUnderH

abbrev Grid := ℤ × ℤ

abbrev Held := {z : St // held z}

def bit (b : Bool) : ℤ := if b then 1 else 0

def place (p : Grid × Held) : Grid :=
  (2*p.1.1 + bit (p.2.val.2 3), 2*p.1.2 + bit (p.2.val.2 7))

def next (a : Held) : Held :=
  ⟨knock a.val, (APFOne.TheFamilyOnTheRing.a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter
    _ a.property).1⟩

def along (S : Set Grid) (u v : Grid) : Prop :=
  ∃ a, a ∈ S ∧ corner u a ∧ corner v a

end Seeker.CircuitPlaces139
