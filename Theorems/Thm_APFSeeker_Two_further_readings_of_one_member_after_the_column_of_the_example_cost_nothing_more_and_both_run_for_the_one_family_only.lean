/-
name: APFSeeker_Two_further_readings_of_one_member_after_the_column_of_the_example_cost_nothing_more_and_both_run_for_the_one_family_only
title: Two further readings of one member after the column of the example cost nothing more and both run for the one family only
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 runBoth, together: the two contacts read one after the other.
note: P11 stays counted.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TwoFurtherReadingsAfterAColumn
import Theorems.Thm_APFSeeker_For_the_two_families_of_the_example_one_question_of_two_contacts_of_a_single_member_runs_for_the_one_family_and_not_for_the_other_whichever_way_the_members_are_ordered
import Definitions.Def_APFSeeker_OneColumnOfTheExampleAndAQuestionOfOneOfItsMembers

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw375

open Seeker.Raw374

open APFB01 (physicalClass PhysicalState)

open Astra.OriginalMergeScope (blocks)

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

open Seeker.Raw373

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

include hC in
theorem runBoth (L : Members n) (i j : Rd (width L)) :
    (CtM ofMarks δ C (width L) (seatM ofMarks (width L)) ⟨_,twice L i j⟩ ∧
      calibration δ (width L) (resource (width L) ⟨_,twice L i j⟩) =
        calibration δ (width L) (resource (width L) ⟨_,merged L⟩)) ↔
      finish L i = true ∧ finish L j = true := by
  obtain ⟨y,go,reading,_⟩ := completed ofMarks L
  have paid := (fromSeatPaid ofMarks δ C hC L).1
  unfold twice
  constructor
  · rintro ⟨⟨⟨z,exec⟩,_⟩,_⟩
    obtain ⟨v,fst,_,⟨_,hit2⟩,_⟩ := (executes_append _ _ _ _ _).mp exec
    obtain ⟨u,w,t,⟨rfl,hit⟩,rfl⟩ := (executes_append _ _ _ _ _).mp fst
    change readAgainst (ofMarks.outs _ u.1) j = true at hit2
    rw [uniqueEnd _ w go,reading] at hit hit2
    exact ⟨hit,hit2⟩
  · rintro ⟨hi,hj⟩
    have mi : i ∈ marked (finish L) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    have mj : j ∈ marked (finish L) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    have same : calibration δ (width L) (resource (width L) ⟨_,twice L i j⟩) =
        calibration δ (width L) (resource (width L) ⟨_,merged L⟩) := by
      rw [twice,APFSib.HeldRingWorld.bill,APFSib.HeldRingWorld.bill,drawAtEnd,drawAtEnd,merged,after_draws,testWord_draws]
      simp [Finset.insert_eq_of_mem mi,Finset.insert_eq_of_mem mj]
    refine ⟨⟨⟨_,(executes_append _ _ _ _ _).mpr
      ⟨_,(executes_append _ _ _ _ _).mpr ⟨y,go,_,⟨rfl,?_⟩,rfl⟩,_,⟨rfl,?_⟩,rfl⟩⟩,
      same.le.trans paid.2⟩,same⟩
    · rwa [reading]
    · change readAgainst (ofMarks.outs _ y.1) j = true
      rwa [reading]

include hC in
theorem together (c a : Bool) :
    (replayPair δ C c a 0 ∨ replayPair δ C c a 2) ↔ c = false := by
  have e (r : Fin 8) :
      replayPair δ C c a r ↔ ask δ C c a (r,false) ∧ ask δ C c a (r,true) := by
    have t (b : Bool) : ask δ C c a (r,b) ↔ finish (loadPair c a) (r,b) = true :=
      (fromSeatPaid ofMarks δ C hC _).2.1 _
    unfold replayPair
    dsimp only
    rw [← spent δ c a,runBoth δ C hC,t,t]
  rw [e,e]
  exact test δ C hC c a

end Seeker.Raw375
