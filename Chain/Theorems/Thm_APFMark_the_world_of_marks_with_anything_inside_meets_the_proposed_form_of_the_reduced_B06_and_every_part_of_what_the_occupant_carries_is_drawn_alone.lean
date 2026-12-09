/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_the_world_of_marks_with_anything_inside_meets_the_proposed_form_of_the_reduced_B06_and_every_part_of_what_the_occupant_carries_is_drawn_alone
title: The world of marks with anything inside meets this seat's proposed form of the reduced B06, sentences 1 to 9, whatever is drawn inside the marks: each distinction is recorded one way, every record kept is the record of something drawn, and every part of what the occupant carries is drawn alone
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's words of 2026-11-26, 08:11 Pacific time ("Yes, let’s continue to build this out -
 save it all to Google Drive."). A direction. No ruling.
 CONSULTED FIRST. Thm_APFMark_the_world_with_a_list_meets_the_proposed_form_of_the_reduced_B06_...
 (pass 201), read in full today; it is carried to the new data line for line by a script.
 Def_APF_B06_DeclaredInput_r2_proposed (this seat's proposed form; it is not a declared form of
 record).
status: every theorem is said of SUPPLIED data, the world of Def_APFMark_TheWorldOfMarksWithAnythingInside.
 The form met is this seat's PROPOSED form of the reduced B06 and is not certified. It holds here
 because a protocol keeps records at the places' own cells only, and a distinction needs the record of
 its own place and no other: both are supplied.
statement: a distinction is recorded one way; every record kept is the record of something drawn; the
 protocol of a set of places draws exactly their distinctions; the distinctions of the places of a
 family are the family; every family is drawn alone; every part of what the occupant carries is drawn
 alone; the world meets the proposed form of the reduced B06.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed
import Theorems.Thm_APFB06_the_typings_of_the_reduced_B06_are_carried_along_a_renaming_of_the_distinctions
import Theorems.Thm_APFMark_the_world_of_marks_with_anything_inside_meets_the_declared_forms_whatever_is_drawn_inside_the_marks_when_every_combination_of_sides_is_held

set_option autoImplicit false
namespace APFMark.Inside

open LawsOfForm
open APFMark.OnePlace (setBeside)
open APFMark.Places (Row Proc)

/-! ## Part 1. The proposed form of the reduced B06 -/

/-- A distinction is recorded one way: its record is that of its place, the same in every protocol,
and a protocol draws it exactly when it keeps that record. -/
theorem a_distinction_is_recorded_one_way (g : Ctx) :
    APFPaper1.Source.OneRecordEach (maint g) (suff g) (uses g) := by
  refine ⟨fun d => {placeOf g d}, fun p d => ⟨?_, ?_⟩⟩
  · rintro ⟨sigma, hs, hsuff, _⟩ r hr
    rw [Set.mem_singleton_iff.mp hr]
    exact hs hsuff
  · intro h
    exact ⟨maint g p, fun _ hr => hr, h (Set.mem_singleton _), trivial⟩

/-- Every record a protocol keeps is the record of something it draws: the distinction of that
place. -/
theorem every_record_kept_is_the_record_of_something_drawn (g : Ctx) :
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
theorem the_protocol_of_a_set_of_places_draws_exactly_their_distinctions (g : Ctx)
    (T : Finset (Fin (g.dims.1 + 1))) :
    APFPaper1.Source.DrawsExactly (maint g) (suff g) (uses g) (fun _ => True)
      (pOf g (marksAt g T)) (heldOf g T) := by
  refine ⟨the_protocol_of_the_carried_places_serves_what_the_occupant_carries g T, ?_⟩
  rintro d _ ⟨sigma, hs, hsuff, _⟩
  have h1 : placeOf g d ∈ (↑(kept g (pOf g (marksAt g T))) : Set (Fin (g.dims.1 + 1))) := hs hsuff
  rw [the_protocol_of_a_set_of_places_keeps_those_places] at h1
  exact (a_distinction_is_carried_exactly_when_its_place_is g T d).mpr (Finset.mem_coe.mp h1)

/-- The distinctions of the places of a family are the family. -/
theorem the_distinctions_of_the_places_of_a_family_are_the_family (g : Ctx)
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
theorem every_family_is_drawn_alone_by_the_protocol_of_its_places (g : Ctx)
    (S : Finset (Dist g)) :
    APFPaper1.Source.DrawsExactly (maint g) (suff g) (uses g) (fun _ => True)
      (pOf g (marksAt g (S.image (placeOf g)))) S := by
  have h := the_protocol_of_a_set_of_places_draws_exactly_their_distinctions g
    (S.image (placeOf g))
  rw [the_distinctions_of_the_places_of_a_family_are_the_family] at h
  exact h

theorem every_part_of_what_the_occupant_carries_is_drawn_alone (g : Ctx)
    (H : Finset (Fin (g.dims.1 + 1))) :
    APFPaper1.Source.EveryPartDrawnAlone (maint g) (suff g) (uses g) (fun _ => True)
      (heldOf g H) :=
  fun S _ => ⟨pOf g (marksAt g (S.image (placeOf g))),
    every_family_is_drawn_alone_by_the_protocol_of_its_places g S⟩

/-- The world meets this seat's proposed form of the reduced B06, sentences 1 to 9, with every task
tested and epsilon one, whatever is drawn inside the marks. The alignment shown is that of two places
with nothing inside, both carried. -/
theorem the_world_of_marks_with_anything_inside_meets_the_proposed_form_of_the_reduced_B06 :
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
  refine ⟨⟨⟨plain, alignOf each_distinction_is_fixed_by_what_can_follow plain Finset.univ⟩,
    ⟨plain, Finset.univ, rfl⟩, ?_, ?_, pOf plain (marksAt plain Finset.univ),
    the_protocol_of_the_carried_places_is_in_the_joint_class plain Finset.univ,
    ⟨((fun _ => marked, fun _ => marked) : St plain), every_protocol_can_follow_the_row_of_marks plain _⟩, ?_, ?_⟩, fun g => ⟨?_, ?_,
    ⟨one_pos, kept g, fun p => rfl, fun p => ?_⟩, pOf g (marksAt g ∅), ?_⟩⟩
  · exact Finset.map_nonempty.mpr (Finset.univ_nonempty.image (dd plain))
  · refine le_trans (sInf_le ⟨pOf plain (marksAt plain Finset.univ),
      the_protocol_of_the_carried_places_is_in_the_joint_class plain Finset.univ, rfl⟩) ?_
    exact ENNReal.coe_le_coe.mpr
      (the_protocol_of_the_carried_places_bills_no_more_than_the_capacity plain Finset.univ)
  · exact APFB06.drawing_exactly_is_carried_along_a_renaming
      (APFB06.taskEquiv (follows plain) (Delta plain) (each_distinction_is_fixed_by_what_can_follow plain))
      (maint plain) (suff plain) (uses plain) (fun _ : Dist plain => True) (pOf plain (marksAt plain Finset.univ)) _
      (heldOf plain Finset.univ) (a_task_is_carried_exactly_when_its_distinction_is plain Finset.univ)
      (the_protocol_of_a_set_of_places_draws_exactly_their_distinctions plain Finset.univ)
  · exact APFB06.every_part_drawn_alone_is_carried_along_a_renaming
      (APFB06.taskEquiv (follows plain) (Delta plain) (each_distinction_is_fixed_by_what_can_follow plain))
      (maint plain) (suff plain) (uses plain) (fun _ : Dist plain => True) _ (heldOf plain Finset.univ)
      (a_task_is_carried_exactly_when_its_distinction_is plain Finset.univ)
      (every_part_of_what_the_occupant_carries_is_drawn_alone plain Finset.univ)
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
      (maint g) (suff g) (uses g) (fun _ : Dist g => True) (pOf g (marksAt g ∅)) ∅ ∅
      (fun t => ⟨fun ht => absurd ht (Finset.notMem_empty t),
        fun ht => absurd ht (Finset.notMem_empty _)⟩) h


end APFMark.Inside
