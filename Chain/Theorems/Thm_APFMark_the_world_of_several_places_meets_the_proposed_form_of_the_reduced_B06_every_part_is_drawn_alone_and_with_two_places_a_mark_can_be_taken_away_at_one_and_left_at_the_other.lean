/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_the_world_of_several_places_meets_the_proposed_form_of_the_reduced_B06_every_part_is_drawn_alone_and_with_two_places_a_mark_can_be_taken_away_at_one_and_left_at_the_other
title: The world of several places meets this seat's proposed form of the reduced B06, sentences 1 to 9: every family of its distinctions is drawn alone by the protocol of its places; and, said of every process, one that leaves no mark anywhere changes no value or erases somewhere, while with two places a process can take a mark away at one place and leave a mark at the other
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 06:20 Pacific time ("Yes"), given to this seat's question "Shall I
 build the world of several places next?" A direction. No ruling.
 CONSULTED FIRST. Def_APF_B06_DeclaredInput_r2_proposed (this seat's proposed form of the reduced B06,
 sentences 1 to 9; a proposal and not a live node) with Def_APFPaper1_DrawsExactly,
 Def_APFPaper1_OneRecordEach and Def_APFPaper1_DrawingIsKeeping.
 Thm_APFB06_the_typings_of_the_reduced_B06_are_carried_along_a_renaming_of_the_distinctions (this
 seat's), by which each statement said of the distinctions is carried to B06's tasks.
 Thm_APFPaper6_the_mark_world_meets_the_proposed_form_of_the_reduced_B06 (this seat's, 2026-11-20), whose
 order of proof is followed. The two theorem files of pass 196 and the first of this pass.
status: PART 1 is said of SUPPLIED data (Def_APFMark_TheWorldOfSeveralPlaces). The form met is a PROPOSED
 form of this seat's; no declared form of the reduced B06 is a live node. PART 2 is arithmetic on rows of
 the archive's arrangements; the reading it tests, that what a process keeps at a place is the mark left
 there when it is given nothing, is a TYPING CHOICE and is not ruled. Nothing here follows from the
 declared forms.
statement: PART 1. One record each; every record kept is the record of something drawn; the protocol of a
 set of places draws exactly the distinctions of those places; the distinctions of the places of a
 family are the family; every family is drawn alone by some protocol; the proposed form of the reduced
 B06. PART 2. A process that leaves no mark at any place when given nothing changes no value at any
 place, or at some place leaves unmarked whatever it is given; with two places a process can take a
 mark away at one place and leave a mark at the other.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed
import Theorems.Thm_APFB06_the_typings_of_the_reduced_B06_are_carried_along_a_renaming_of_the_distinctions
import Theorems.Thm_APFMark_the_world_of_several_places_meets_the_declared_forms_costs_add_and_A2_keeps_exactly_what_the_occupant_carries
import Theorems.Thm_APFMark_the_world_of_one_place_meets_the_proposed_form_of_the_reduced_B06_and_said_of_every_process_the_sentence_on_keeping_no_record_fails_only_for_what_erases

set_option autoImplicit false
namespace APFMark.Places

open LawsOfForm
open APFMark.OnePlace (setBeside)

/-! ## Part 1. The proposed form of the reduced B06 -/

/-- A distinction is recorded one way: its record is that of its place, the same in every protocol,
and a protocol draws it exactly when it keeps that record. -/
theorem a_distinction_is_recorded_one_way (g : Nat) :
    APFPaper1.Source.OneRecordEach (maint g) (suff g) (uses g) := by
  refine ⟨fun d => {placeOf g d}, fun p d => ⟨?_, ?_⟩⟩
  · rintro ⟨sigma, hs, hsuff, _⟩ r hr
    rw [Set.mem_singleton_iff.mp hr]
    exact hs hsuff
  · intro h
    exact ⟨maint g p, fun _ hr => hr, h (Set.mem_singleton _), trivial⟩

/-- Every record a protocol keeps is the record of something it draws: the distinction of that
place. -/
theorem every_record_kept_is_the_record_of_something_drawn (g : Nat) :
    APFPaper1.Source.EveryRecordIsDrawn (maint g) (suff g) (uses g) (fun _ => True) := by
  intro p r hr
  refine ⟨{dd g r}, Finset.singleton_nonempty _, fun _ _ => trivial, ?_, ?_⟩
  · intro d hd
    rw [Finset.mem_singleton.mp hd]
    refine ⟨maint g p, fun _ h => h, ?_, trivial⟩
    show placeOf g (dd g r) ∈ maint g p
    rw [the_distinction_of_a_place_has_that_place]
    exact hr
  · intro q hq
    obtain ⟨sigma, hs, hsuff, _⟩ := hq (dd g r) (Finset.mem_singleton_self _)
    have h1 : placeOf g (dd g r) ∈ sigma := hsuff
    rw [the_distinction_of_a_place_has_that_place] at h1
    exact hs h1

/-- The protocol of a set of places draws exactly the distinctions of those places. -/
theorem the_protocol_of_a_set_of_places_draws_exactly_their_distinctions (g : Nat)
    (T : Finset (Fin (g + 1))) :
    APFPaper1.Source.DrawsExactly (maint g) (suff g) (uses g) (fun _ => True)
      (pOf g (rowOf g T)) (heldOf g T) := by
  refine ⟨the_protocol_of_the_carried_places_serves_what_the_occupant_carries g T, ?_⟩
  rintro d _ ⟨sigma, hs, hsuff, _⟩
  have h1 : placeOf g d ∈ (↑(kept g (pOf g (rowOf g T))) : Set (Fin (g + 1))) := hs hsuff
  rw [the_protocol_of_a_set_of_places_keeps_those_places] at h1
  exact (a_distinction_is_carried_exactly_when_its_place_is g T d).mpr (Finset.mem_coe.mp h1)

/-- The distinctions of the places of a family are the family. -/
theorem the_distinctions_of_the_places_of_a_family_are_the_family (g : Nat)
    (S : Finset (Dist g)) : heldOf g (S.image (placeOf g)) = S := by
  ext d
  rw [a_distinction_is_carried_exactly_when_its_place_is]
  constructor
  · intro h
    obtain ⟨e, he, hpe⟩ := Finset.mem_image.mp h
    rw [← two_distinctions_of_one_place_are_one g e d hpe]
    exact he
  · intro h
    exact Finset.mem_image.mpr ⟨d, h, rfl⟩

/-- Every family of the distinctions of a context is drawn alone: the protocol of its places draws
exactly it. So every part of what the occupant carries is drawn alone. -/
theorem every_family_is_drawn_alone_by_the_protocol_of_its_places (g : Nat)
    (S : Finset (Dist g)) :
    APFPaper1.Source.DrawsExactly (maint g) (suff g) (uses g) (fun _ => True)
      (pOf g (rowOf g (S.image (placeOf g)))) S := by
  have h := the_protocol_of_a_set_of_places_draws_exactly_their_distinctions g
    (S.image (placeOf g))
  rw [the_distinctions_of_the_places_of_a_family_are_the_family] at h
  exact h

theorem every_part_of_what_the_occupant_carries_is_drawn_alone (g : Nat)
    (H : Finset (Fin (g + 1))) :
    APFPaper1.Source.EveryPartDrawnAlone (maint g) (suff g) (uses g) (fun _ => True)
      (heldOf g H) :=
  fun S _ => ⟨pOf g (rowOf g (S.image (placeOf g))),
    every_family_is_drawn_alone_by_the_protocol_of_its_places g S⟩

/-- The world meets this seat's proposed form of the reduced B06, sentences 1 to 9, with every task
tested and epsilon one. The alignment shown is that of two places, both carried. -/
theorem the_world_of_several_places_meets_the_proposed_form_of_the_reduced_B06 :
    APFB06.AmendedB06_20261118_proposed follows
      (fun g => APFB06.physicalDomain (follows g) (Delta g)
        (each_distinction_is_fixed_by_what_can_follow g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s
          (APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t))
        (fun p t s => uses g p
          (APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t) s))
      wholeRes calibration cap (actualJoint each_distinction_is_fixed_by_what_can_follow) maint
      (fun g p s t => suff g p s
        (APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t))
      (fun g p t s => uses g p
        (APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g) t) s)
      (fun _ _ => True) (fun _ => 1) := by
  refine ⟨⟨⟨1, alignOf each_distinction_is_fixed_by_what_can_follow 1 Finset.univ⟩,
    ⟨1, Finset.univ, rfl⟩, ?_, ?_, pOf 1 (rowOf 1 Finset.univ),
    the_protocol_of_the_carried_places_is_in_the_joint_class 1 Finset.univ,
    ⟨fun _ => marked, every_protocol_can_follow_the_row_of_marks 1 _⟩, ?_, ?_⟩, fun g => ⟨?_, ?_,
    ⟨one_pos, kept g, fun p => rfl, fun p => ?_⟩, pOf g (rowOf g ∅), ?_⟩⟩
  · exact Finset.map_nonempty.mpr (Finset.univ_nonempty.image (dd 1))
  · refine le_trans (sInf_le ⟨pOf 1 (rowOf 1 Finset.univ),
      the_protocol_of_the_carried_places_is_in_the_joint_class 1 Finset.univ, rfl⟩) ?_
    exact ENNReal.coe_le_coe.mpr
      (the_protocol_of_the_carried_places_bills_no_more_than_the_capacity 1 Finset.univ)
  · exact APFB06.drawing_exactly_is_carried_along_a_renaming
      (APFB06.taskEquiv (follows 1) (Delta 1) (each_distinction_is_fixed_by_what_can_follow 1))
      (maint 1) (suff 1) (uses 1) (fun _ : Dist 1 => True) (pOf 1 (rowOf 1 Finset.univ)) _
      (heldOf 1 Finset.univ) (a_task_is_carried_exactly_when_its_distinction_is 1 Finset.univ)
      (the_protocol_of_a_set_of_places_draws_exactly_their_distinctions 1 Finset.univ)
  · exact APFB06.every_part_drawn_alone_is_carried_along_a_renaming
      (APFB06.taskEquiv (follows 1) (Delta 1) (each_distinction_is_fixed_by_what_can_follow 1))
      (maint 1) (suff 1) (uses 1) (fun _ : Dist 1 => True) _ (heldOf 1 Finset.univ)
      (a_task_is_carried_exactly_when_its_distinction_is 1 Finset.univ)
      (every_part_of_what_the_occupant_carries_is_drawn_alone 1 Finset.univ)
  · exact APFB06.one_record_each_is_carried_along_a_renaming
      (APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g))
      (maint g) (suff g) (uses g) (a_distinction_is_recorded_one_way g)
  · exact APFB06.every_record_drawn_is_carried_along_a_renaming
      (APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g))
      (maint g) (suff g) (uses g) (fun _ : Dist g => True)
      (every_record_kept_is_the_record_of_something_drawn g)
  · rw [the_bill_is_the_number_of_records_kept, one_mul]
  · have h := the_protocol_of_a_set_of_places_draws_exactly_their_distinctions g ∅
    rw [show heldOf g ∅ = ∅ from Finset.image_empty _] at h
    exact APFB06.drawing_exactly_is_carried_along_a_renaming
      (APFB06.taskEquiv (follows g) (Delta g) (each_distinction_is_fixed_by_what_can_follow g))
      (maint g) (suff g) (uses g) (fun _ : Dist g => True) (pOf g (rowOf g ∅)) ∅ ∅
      (fun t => ⟨fun ht => absurd ht (Finset.notMem_empty t),
        fun ht => absurd ht (Finset.notMem_empty _)⟩) h

/-! ## Part 2. What is kept, read on every process -/

/-- A process that leaves no mark at any place when it is given nothing changes no value at any place,
or at some place it leaves unmarked whatever it is given. -/
theorem a_process_that_leaves_no_mark_anywhere_changes_no_value_or_erases_somewhere (g : Nat)
    (c : Proc g) (h0 : ∀ i, value (fill (c i) Form.blank) = false) :
    (∀ (i : Fin (g + 1)) (x : Form), value (fill (c i) x) = value x) ∨
      ∃ i : Fin (g + 1), ∀ x : Form, value (fill (c i) x) = false := by
  by_cases h : ∃ i : Fin (g + 1), value (fill (c i) marked) = false
  · obtain ⟨i, hi⟩ := h
    right
    refine ⟨i, ?_⟩
    rcases APFMark.OnePlace.a_process_that_leaves_no_mark_when_given_nothing_changes_no_value_or_leaves_everything_unmarked
      (c i) (h0 i) with h1 | h1
    · have h2 := h1 marked
      rw [hi] at h2
      exact absurd h2 (by decide)
    · exact h1
  · left
    intro i x
    have hi : value (fill (c i) marked) = true := by
      cases hv : value (fill (c i) marked)
      · exact absurd ⟨i, hv⟩ h
      · rfl
    exact APFMark.OnePlace.a_process_that_leaves_no_mark_when_given_nothing_and_takes_none_away_changes_no_value
      (c i) (h0 i) hi x

/-- With two places a process can take a mark away at one place and leave a mark at the other: at the
first it leaves no mark when given nothing and leaves the mark unmarked; at the second it leaves a mark
when given nothing. -/
theorem with_two_places_a_process_can_take_a_mark_away_at_one_and_leave_a_mark_at_the_other :
    ∃ c : Proc 1, value (fill (c 0) Form.blank) = false ∧ value (fill (c 0) marked) = false ∧
      value (fill (c 1) Form.blank) = true :=
  ⟨fun j => if j = 0 then Hole.under (Hole.before Hole.here marked) else setBeside marked,
    by decide, by decide, by decide⟩

end APFMark.Places
