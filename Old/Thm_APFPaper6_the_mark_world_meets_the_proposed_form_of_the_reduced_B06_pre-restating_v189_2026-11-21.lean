/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_the_mark_world_meets_the_proposed_form_of_the_reduced_B06
title: The place with three marks meets the form proposed in pass 95 for sentences 1 to 9 of the reduced B06, at the binding under which it meets B06's present declared form, with every distinction of a context counted as tested and one unit a record
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. This seat's Thm_APFPaper6_the_mark_world_meets_the_eight_declared_forms
 (pass 86): the statement and proof of the_mark_world_meets_B06, whose binding and witnesses are used
 here unchanged. This seat's Thm_APFPaper6_the_mark_world_meets_the_forms_on_file_for_the_rest_of_B06
 (pass 87): the statements and proofs of every_record_kept_is_drawn, the_bill_is_one_unit_a_record,
 the_empty_protocol_draws_nothing, the_occupants_protocol_draws_exactly_its_family and
 every_part_of_the_occupants_family_is_drawn_alone, which are used here. Def_APFPaper6_MarkWorldSourceData
 (the definitions used). Def_APFB06_PhysicalDomain (taskEquiv, physicalDomain) and
 Def_APFB06_ExtensionalJoint. The pull-back seat's Def_APFPaper1_OneRecordEach and
 Def_APFPaper1_DrawsExactly, bytes unchanged. The proposed inputs revision 2026-11-18.1 (the pull-back
 seat's; not installed; no permission line), its B06 sentences, read on the build machine in pass 95.
 FOUNDATION_INPUTS revision 2026-11-18.3, hash re-read on the build machine on 2026-11-20.
status: PROVED of SUPPLIED data. A consistency statement: the proposed form has a world. The form is
 this seat's PROPOSAL (pass 95) for sentences of a B06 that is itself a proposal and is not installed.
 SUPPLIED here and not ruled: that every distinction of a context counts as tested; that epsilon is
 one unit in every context.
consumes_inputs: none as hypotheses.
statement:
 - (one_record_each_in_each_context) in each context each distinction has one record, and a protocol
   draws the distinction exactly when it keeps that record. New of this world.
 - (a_task_is_carried_iff_its_distinction_is_held,
   the_occupants_protocol_draws_exactly_the_carried_family,
   every_part_of_the_carried_family_is_drawn_alone) the occupant's side, said of B06's tasks.
 - (the_mark_world_meets_the_proposed_form_of_the_reduced_B06) the proposed form holds.
 - (the_present_form_of_B06_again_from_the_proposed_form,
   in_the_mark_world_holding_nothing_costs_nothing_from_the_proposed_form,
   in_the_mark_world_the_family_reading_holds_from_the_proposed_form) pass 95's consequences, read
   off in this world.
not claimed: that the proposed form is faithful to the sentences; that it is a declared form; that
 the reduced B06 is installed; sentences 10 and 11 of the reduced B06, which are not in the form; that
 a world on the grid or with two ways meets the form. No lane. No claim that the transfer is forced,
 that the carrier gap is closed or narrowed, or that Born is derived.
axioms: none outside propext, Classical.choice, Quot.sound.
-/
import Definitions.Def_APF_B06_DeclaredInput_r2_proposed
import Theorems.Thm_APFB06_the_typings_of_the_reduced_B06_are_carried_along_a_renaming_of_the_distinctions
import Theorems.Thm_APFB06_the_proposed_form_of_the_reduced_B06_and_what_it_gives
import Theorems.Thm_APFPaper6_the_mark_world_meets_the_forms_on_file_for_the_rest_of_B06

set_option autoImplicit false
open Function
open APFPaper1.Continuation APFPaper1.NarrowOnWords APFPaper1.Source APFPaper5.K1 APFPaper5.K2
open APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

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

end APFPaper6.MarkWorld
