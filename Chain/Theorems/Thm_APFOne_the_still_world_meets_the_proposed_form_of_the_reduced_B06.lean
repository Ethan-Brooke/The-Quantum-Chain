/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFOne_the_still_world_meets_the_proposed_form_of_the_reduced_B06
title: The still world meets the proposed form of the reduced B06, as the mark world does
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 14:55 Pacific: "File this as the close-out plan and start"; the plan
 (Amendment F, item 1), the from-the-inputs check as put to him at 11:57 and in this seat's advice on the point of
 order: re-run the world where nothing moves against inputs revision 2026-11-20.2. FOUNDATION_INPUTS at
 2026-11-20.2 (sha256 05c831bf...), its six commitments. The mark world of Paper 6 and its files of passes 95 to 99,
 from which this file is made.
status: Every statement is about the SUPPLIED still world (and, in the last file, the SUPPLIED mark world). Nothing is
 derived from the inputs. The form of the reduced B06 is the proposed form on file, PROPOSED_NOT_CERTIFIED. Theorem
 names are kept as in the mark world's files; here they are said of the still world, in namespace APFOne.StillWorld.
statement: in words.
 1. The theorems of Thm_APFPaper6_the_mark_world_meets_the_proposed_form_of_the_reduced_B06, said of the still world.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed
import Theorems.Thm_APFB06_the_typings_of_the_reduced_B06_are_carried_along_a_renaming_of_the_distinctions
import Theorems.Thm_APFB06_the_proposed_form_of_the_reduced_B06_and_what_it_gives
import Theorems.Thm_APFOne_the_still_world_meets_the_forms_on_file_for_the_rest_of_B06

set_option autoImplicit false
open Function
open APFPaper1.Continuation APFPaper1.NarrowOnWords APFPaper1.Source APFPaper5.K1 APFPaper5.K2
open APFPaper6.TurnRule3

namespace APFOne.StillWorld

/-- In each context each distinction has one record, and a protocol draws the distinction exactly
when it keeps that record. -/
theorem one_record_each_in_each_context (g : Fin 3) :
    OneRecordEach (maint g) (suff g) (uses g) := by
  refine ⟨fun d => {recOf g d}, fun p d => ?_⟩
  constructor
  · rintro ⟨sigma, hs, hd, _⟩
    intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    exact hs hd
  · intro h
    exact ⟨maint g p, fun _ hr => hr, h (Set.mem_singleton _), trivial⟩

/-- A task of B06 is in the occupant's carried family exactly when the distinction it names is in
the family the occupant holds. -/
theorem a_task_is_carried_iff_its_distinction_is_held
    (t : APFB06.Task (InClass 0)
      (APFB06.physicalDomain (InClass 0) (Delta 0) (each_distinction_respects 0))) :
    t ∈ (alignA each_distinction_respects).carried ↔
      APFB06.taskEquiv (InClass 0) (Delta 0) (each_distinction_respects 0) t ∈ heldD := by
  constructor
  · intro ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
    show (APFB06.taskEquiv (InClass 0) (Delta 0) (each_distinction_respects 0))
      ((APFB06.taskEquiv (InClass 0) (Delta 0) (each_distinction_respects 0)).symm d) ∈ heldD
    rw [Equiv.apply_symm_apply]
    exact hd
  · intro ht
    exact Finset.mem_map.mpr
      ⟨APFB06.taskEquiv (InClass 0) (Delta 0) (each_distinction_respects 0) t, ht,
        Equiv.symm_apply_apply _ t⟩

/-- The occupant's protocol draws exactly the occupant's carried family, said of B06's tasks. -/
theorem the_occupants_protocol_draws_exactly_the_carried_family :
    DrawsExactly (maint 0)
      (fun p s t => suff 0 p s
        (APFB06.taskEquiv (InClass 0) (Delta 0) (each_distinction_respects 0) t))
      (fun p t s => uses 0 p
        (APFB06.taskEquiv (InClass 0) (Delta 0) (each_distinction_respects 0) t) s)
      (fun _ => True) pKeep (alignA each_distinction_respects).carried :=
  APFB06.drawing_exactly_is_carried_along_a_renaming
    (APFB06.taskEquiv (InClass 0) (Delta 0) (each_distinction_respects 0)) (maint 0) (suff 0)
    (uses 0) (fun _ : Dist 0 => True) pKeep _ heldD a_task_is_carried_iff_its_distinction_is_held
    the_occupants_protocol_draws_exactly_its_family

/-- Every part of the occupant's carried family is drawn alone by a protocol, said of B06's tasks. -/
theorem every_part_of_the_carried_family_is_drawn_alone :
    EveryPartDrawnAlone (maint 0)
      (fun p s t => suff 0 p s
        (APFB06.taskEquiv (InClass 0) (Delta 0) (each_distinction_respects 0) t))
      (fun p t s => uses 0 p
        (APFB06.taskEquiv (InClass 0) (Delta 0) (each_distinction_respects 0) t) s)
      (fun _ => True) (alignA each_distinction_respects).carried :=
  APFB06.every_part_drawn_alone_is_carried_along_a_renaming
    (APFB06.taskEquiv (InClass 0) (Delta 0) (each_distinction_respects 0)) (maint 0) (suff 0)
    (uses 0) (fun _ : Dist 0 => True) _ heldD a_task_is_carried_iff_its_distinction_is_held
    every_part_of_the_occupants_family_is_drawn_alone

/-- The place with three marks meets the form proposed for sentences 1 to 9 of the reduced B06. -/
theorem the_mark_world_meets_the_proposed_form_of_the_reduced_B06 :
    APFB06.AmendedB06_20261118_proposed InClass
      (fun g => APFB06.physicalDomain (InClass g) (Delta g) (each_distinction_respects g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s
          (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t))
        (fun p t s => uses g p
          (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t) s))
      wholeRes calibration cap (actualJoint each_distinction_respects) maint
      (fun g p s t => suff g p s
        (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t))
      (fun g p t s => uses g p
        (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t) s)
      (fun _ _ => True) (fun _ => 1) := by
  have hserve : pKeep ∈ APFB06.extensionalJoint (maint 0)
      (fun p s t => suff 0 p s
        (APFB06.taskEquiv (InClass 0) (Delta 0) (each_distinction_respects 0) t))
      (fun p t s => uses 0 p
        (APFB06.taskEquiv (InClass 0) (Delta 0) (each_distinction_respects 0) t) s)
      (alignA each_distinction_respects).carried :=
    the_occupants_protocol_draws_exactly_the_carried_family.1
  have hb : calibration 0 (wholeRes 0 pKeep) ≤ cap 0 := in_budget 0 pKeep.val
  refine ⟨⟨⟨0, alignA each_distinction_respects⟩, Set.mem_singleton _, ?_, ?_, pKeep, hserve,
    ⟨occ, ⟨⟨occ, occ, ⟨rfl, rfl⟩, rfl⟩, in_budget _ _⟩⟩,
    the_occupants_protocol_draws_exactly_the_carried_family,
    every_part_of_the_carried_family_is_drawn_alone⟩, fun g => ⟨?_, ?_,
    ⟨one_pos, keptP g, the_bill_is_one_unit_a_record g⟩, pOf g [], ?_⟩⟩
  · exact Finset.map_nonempty.mpr ⟨dd 0 true, Finset.mem_singleton_self _⟩
  · refine le_trans (sInf_le ⟨pKeep, hserve, rfl⟩) ?_
    exact ENNReal.coe_le_coe.mpr hb
  · exact APFB06.one_record_each_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g)) (maint g) (suff g)
      (uses g) (one_record_each_in_each_context g)
  · exact APFB06.every_record_drawn_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g)) (maint g) (suff g)
      (uses g) (fun _ : Dist g => True) (every_record_kept_is_drawn g)
  · exact APFB06.drawing_exactly_is_carried_along_a_renaming
      (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g)) (maint g) (suff g)
      (uses g) (fun _ : Dist g => True) (pOf g []) ∅ ∅
      (fun t => ⟨fun h => absurd h (Finset.notMem_empty t),
        fun h => absurd h (Finset.notMem_empty _)⟩)
      (the_empty_protocol_draws_nothing g)

/-- The present declared form of B06, again, this time from the proposed form. -/
theorem the_present_form_of_B06_again_from_the_proposed_form :
    APFB06.AmendedB06_20260914 InClass
      (fun g => APFB06.physicalDomain (InClass g) (Delta g) (each_distinction_respects g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s
          (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t))
        (fun p t s => uses g p
          (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t) s))
      wholeRes calibration cap (actualJoint each_distinction_respects) :=
  APFB06.the_proposed_form_gives_the_form_of_2026_09_14 _ _ _ _ _ _ _ _ _ _ _ _ _
    the_mark_world_meets_the_proposed_form_of_the_reduced_B06

/-- In each context of this world a protocol that draws nothing bills nothing, read off the proposed
form. -/
theorem in_the_mark_world_holding_nothing_costs_nothing_from_the_proposed_form (g : Fin 3) :
    HoldingNothingFree (wholeRes g) (calibration g) (maint g) :=
  APFB06.the_proposed_form_gives_that_holding_nothing_costs_nothing _ _ _ _ _ _ _ _ _ _ _ _ _
    the_mark_world_meets_the_proposed_form_of_the_reduced_B06 g

/-- In each context of this world the family reading of the sentence on every record kept holds at
the budget six, read off the proposed form. -/
theorem in_the_mark_world_the_family_reading_holds_from_the_proposed_form (g : Fin 3) :
    EveryRecordIsNeededForATestedFamily (wholeRes g) (calibration g) (maint g)
      (fun p s t => suff g p s
        (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t))
      (fun p t s => uses g p
        (APFB06.taskEquiv (InClass g) (Delta g) (each_distinction_respects g) t) s)
      (fun _ => True) 6 :=
  APFB06.the_proposed_form_gives_the_family_reading_where_every_protocol_is_in_budget _ _ _ _ _ _ _
    _ _ _ _ _ _ the_mark_world_meets_the_proposed_form_of_the_reduced_B06 g 6
    (fun p => by
      have h := in_budget g p.val
      have h' : ((calibration g (wholeRes g p) : NNReal) : ℝ) ≤ ((cap g : NNReal) : ℝ) :=
        NNReal.coe_le_coe.mpr h
      have hc : ((cap g : NNReal) : ℝ) = 6 := by
        show (((6 : NNReal)) : ℝ) = 6
        norm_num
      rw [hc] at h'
      exact h')

end APFOne.StillWorld
