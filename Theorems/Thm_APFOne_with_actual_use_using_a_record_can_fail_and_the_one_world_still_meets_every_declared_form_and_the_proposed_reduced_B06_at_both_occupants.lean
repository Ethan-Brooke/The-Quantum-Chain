/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_with_actual_use_using_a_record_can_fail_and_the_one_world_still_meets_every_declared_form_and_the_proposed_reduced_B06_at_both_occupants
title: With actual use in place of use met by fiat, using a set of records to realize a distinction can fail in the one world, and the one world still meets every declared form that speaks of use (B02, B03, B05 and B06 of 2026-09-14) and the proposed reduced B06, with its occupant at either context
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 21:09 Pacific time: "Let’s close the bigger gaps". A direction. No
 ruling. Sib's register of what is supplied, row 1: "FIAT: the clause on use (uses := True)", to be removed
 by "A world where using a record to realize a distinction can fail, with the forms still holding."
status: Every statement is about the SUPPLIED world of
 Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld, with the SUPPLIED use
 relation of Def_APFOne_TheActualUseOfTheOneWorld in place of `uses`. Nothing is derived from the inputs.
 B03 and B05 are retired as inputs in revision 2026-11-20.2 and kept as derived statements; their declared
 forms are unchanged. B06 in the 2026-09-14 form is read off the proposed form; the proposed form's fidelity
 is NOT CERTIFIED. B01, B04, B07a and B07b do not speak of use, so pass 222 covers them unchanged.
statement: in words.
 1. A protocol draws a distinction with actual use exactly when it draws it with use met by fiat: exactly
    when it keeps the distinction's record.
 2. Using can fail: the occupant's protocol keeps a set of records sufficient for the modulator's side
    that it does not use for it, since the set holds the pair's record too.
 3. With actual use the one world meets B02, B03, B05 (every distinction tested, epsilon one) and B06 in the
    form of 2026-09-14.
 4. With actual use it meets the proposed reduced B06 with the bill said of processes, with its occupant
    at the modulator and with its occupant where the coupled step lives.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_TheActualUseOfTheOneWorld
import Theorems.Thm_APFB06_the_proposed_form_of_the_reduced_B06_sees_the_use_relation_only_through_drawing
import Theorems.Thm_APFOne_the_one_world_meets_all_eight_declared_forms_in_every_context_B05s_floor_holding_because_every_bill_is_a_whole_number_the_nested_context_among_them
import Theorems.Thm_APFOne_the_one_world_meets_the_proposed_form_of_the_reduced_B06_with_its_occupant_where_the_coupled_step_lives_and_the_coupled_step_can_follow_the_occupants_state

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne

/-- 1. Drawing with actual use is drawing with use met by fiat. -/
theorem drawing_with_actual_use_is_drawing_with_use_met_by_fiat (g : Ctx) (p : Pr g) (D : Dist g) :
    (∃ sigma : Set (Rec g), sigma ⊆ maint g p ∧ suff g p sigma D ∧ usesActual g p D sigma) ↔
      ∃ sigma : Set (Rec g), sigma ⊆ maint g p ∧ suff g p sigma D ∧ uses g p D sigma := by
  constructor
  · rintro ⟨sigma, hs, hsuf, _⟩
    exact ⟨sigma, hs, hsuf, trivial⟩
  · rintro ⟨sigma, hs, ⟨r, hr, hR⟩, _⟩
    exact ⟨supportOf g p D, fun x hx => hx.1, ⟨r, ⟨hs hr, hR⟩, hR⟩, rfl⟩

/-- 2. Using can fail: the occupant's protocol keeps a set sufficient for the modulator's side that it does
not use for it. -/
theorem using_a_set_of_records_can_fail (p0 : V3) :
    maint gOne (pKeepOne p0) ⊆ maint gOne (pKeepOne p0) ∧
      suff gOne (pKeepOne p0) (maint gOne (pKeepOne p0)) dMarks ∧
      ¬ usesActual gOne (pKeepOne p0) dMarks (maint gOne (pKeepOne p0)) := by
  have hm : Sum.inr 0 ∈ maint gOne (pKeepOne p0) :=
    (what_a_protocol_of_parts_keeps p0 true true _).mpr (Or.inr ⟨rfl, 0, rfl⟩)
  have hg : Sum.inl (APFPaper6.TiedGrid.pairRec (0, 0) p0 false) ∈ maint gOne (pKeepOne p0) :=
    (what_a_protocol_of_parts_keeps p0 true true _).mpr (Or.inl ⟨rfl, rfl⟩)
  refine ⟨fun _ h => h, ⟨Sum.inr 0, hm, the_places_record_reads_dMarks 0⟩, fun hu => ?_⟩
  have hin : Sum.inl (APFPaper6.TiedGrid.pairRec (0, 0) p0 false) ∈ supportOf gOne (pKeepOne p0) dMarks := by
    rw [← hu]; exact hg
  have e := a_distinction_has_one_record gOne _ _ dMarks.val hin.2 (the_places_record_reads_dMarks 0)
  exact Sum.inl_ne_inr e

/-- 3a. With actual use the one world meets B02. -/
theorem the_one_world_meets_B02_with_actual_use (C : NNReal) (hC : 1 ≤ C) :
    APFB02.B02SourceMeaning (Context := Ctx) (X := St) (Q := fun g => WordFrom Fr g)
      (P := fun g => {p : WordFrom Fr g // p ∈ protocols g}) (Record := Rec)
      (InClass C) Delta maint suff usesActual := by
  intro g D
  obtain ⟨h1, h2, p, sigma, hs, hsuf, hu⟩ := the_one_world_meets_B02 C hC g D
  obtain ⟨tau, ht, htsuf, htu⟩ :=
    (drawing_with_actual_use_is_drawing_with_use_met_by_fiat g p D).mpr ⟨sigma, hs, hsuf, hu⟩
  exact ⟨h1, h2, p, tau, ht, htsuf, htu⟩

/-- 3b. With actual use the one world meets B03. -/
theorem the_one_world_meets_B03_with_actual_use :
    APFB03.B03TaskCost (Context := Ctx) (D := fun g => {f : St g → Bool // Delta g f})
      (P := fun g => {p : WordFrom Fr g // p ∈ protocols g}) (R := Res)
      (Record := Rec) wholeRes calibration maint suff usesActual := by
  intro g D
  rw [APFPaper1.Source.familyCost_is_the_same_where_use_draws_alike (wholeRes g) (calibration g) (maint g)
    (suff g) (usesActual g) (uses g) (drawing_with_actual_use_is_drawing_with_use_met_by_fiat g)]
  exact the_one_world_meets_B03 g D

/-- 3c. With actual use the one world meets B05, every distinction tested and epsilon one. -/
theorem the_one_world_meets_B05_with_actual_use (C : NNReal) :
    APFB05.MarginalFloor (Context := Ctx) (D := Dist) (P := Pr) (R := Res) (Record := Rec)
      wholeRes calibration maint suff usesActual (fun _ _ => True)
      (fun g => ((cap C g : NNReal) : ℝ)) (fun _ => (1 : ℝ)) := by
  intro g
  have h := drawing_with_actual_use_is_drawing_with_use_met_by_fiat g
  refine ⟨one_pos, fun S D ht hS hSD hnov => ?_⟩
  rw [APFPaper1.Source.familyAdmissible_is_the_same_where_use_draws_alike (wholeRes g) (calibration g)
    (maint g) (suff g) (usesActual g) (uses g) h] at hS hSD
  rw [APFPaper1.Source.supportNovel_is_the_same_where_use_draws_alike (wholeRes g) (calibration g)
    (maint g) (suff g) (usesActual g) (uses g) h] at hnov
  rw [APFPaper1.Source.familyCost_is_the_same_where_use_draws_alike (wholeRes g) (calibration g) (maint g)
      (suff g) (usesActual g) (uses g) h,
    APFPaper1.Source.familyCost_is_the_same_where_use_draws_alike (wholeRes g) (calibration g) (maint g)
      (suff g) (usesActual g) (uses g) h]
  exact ((the_one_world_meets_B05 C) g).2 S D ht hS hSD hnov

/-- The joint class with actual use is the joint class with use met by fiat. -/
theorem the_joint_class_with_actual_use_is_the_joint_class (C : NNReal) (hr : Respects C) :
    (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (InClass C g) (Delta g) (hr g) t))
        (fun p t s => usesActual g p (APFB06.taskEquiv (InClass C g) (Delta g) (hr g) t) s)) =
      fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (InClass C g) (Delta g) (hr g) t))
        (fun p t s => uses g p (APFB06.taskEquiv (InClass C g) (Delta g) (hr g) t) s) := by
  funext g S
  exact APFPaper1.Source.extensionalJoint_is_the_same_where_use_draws_alike (maint g) _ _ _
    (fun p t => drawing_with_actual_use_is_drawing_with_use_met_by_fiat g p _) S

/-- 3d. With actual use the one world meets B06 in the form of 2026-09-14. -/
theorem the_one_world_meets_B06_of_2026_09_14_with_actual_use (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    APFB06.AmendedB06_20260914 (InClass C)
      (fun g => APFB06.physicalDomain (InClass C g) (Delta g)
        (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g)) protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s (APFB06.taskEquiv (InClass C g) (Delta g)
          (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t))
        (fun p t s => usesActual g p (APFB06.taskEquiv (InClass C g) (Delta g)
          (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t) s))
      wholeRes calibration (cap C)
      (actualJoint C (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC) p0) := by
  rw [the_joint_class_with_actual_use_is_the_joint_class C
    (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC)]
  exact (the_one_world_meets_all_eight_declared_forms_in_every_context C hC p0).1.2.2.2.2.1

/-- 4a. With actual use the one world meets the proposed reduced B06 with its occupant at the
modulator. -/
theorem the_one_world_meets_the_proposed_form_with_actual_use (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    APFB06.AmendedB06_proposed_bill_on_processes (Record := Rec) step resource calibration (cap C)
      (fun g => APFB06.physicalDomain (InClass C g) (Delta g)
        (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g))
      protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s
          (APFB06.taskEquiv (InClass C g) (Delta g)
            (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t))
        (fun p t s => usesActual g p
          (APFB06.taskEquiv (InClass C g) (Delta g)
            (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t) s))
      (actualJoint C (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC) p0) keptFrag
      (fun g p s t => suff g p s
        (APFB06.taskEquiv (InClass C g) (Delta g)
          (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t))
      (fun g p t s => usesActual g p
        (APFB06.taskEquiv (InClass C g) (Delta g)
          (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t) s)
      (fun _ _ => True) (fun _ => 1) := by
  rw [the_joint_class_with_actual_use_is_the_joint_class C
    (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC)]
  exact (APFB06.the_proposed_form_is_the_same_where_use_draws_alike _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun g p t => drawing_with_actual_use_is_drawing_with_use_met_by_fiat g p _)).mpr
    (the_one_world_meets_the_proposed_form_with_the_bill_said_of_processes C hC p0)

/-- 4b. With actual use the one world meets the proposed reduced B06 with its occupant where the coupled
step lives. -/
theorem the_one_world_meets_the_proposed_form_with_actual_use_and_its_occupant_where_the_coupled_step_lives
    (C : NNReal) (hC : 1 ≤ C) (p0 : V3) :
    APFB06.AmendedB06_proposed_bill_on_processes (Record := Rec) step resource calibration (cap C)
      (fun g => APFB06.physicalDomain (InClass C g) (Delta g)
        (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g))
      protocols
      (fun g => APFB06.extensionalJoint (maint g)
        (fun p s t => suff g p s
          (APFB06.taskEquiv (InClass C g) (Delta g)
            (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t))
        (fun p t s => usesActual g p
          (APFB06.taskEquiv (InClass C g) (Delta g)
            (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t) s))
      (actualJointTwo C (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC) p0) keptFrag
      (fun g p s t => suff g p s
        (APFB06.taskEquiv (InClass C g) (Delta g)
          (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t))
      (fun g p t s => usesActual g p
        (APFB06.taskEquiv (InClass C g) (Delta g)
          (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC g) t) s)
      (fun _ _ => True) (fun _ => 1) := by
  rw [the_joint_class_with_actual_use_is_the_joint_class C
    (each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hC)]
  exact (APFB06.the_proposed_form_is_the_same_where_use_draws_alike _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun g p t => drawing_with_actual_use_is_drawing_with_use_met_by_fiat g p _)).mpr
    (the_one_world_meets_the_proposed_form_with_its_occupant_where_the_coupled_step_lives C hC p0)

end APFOne
