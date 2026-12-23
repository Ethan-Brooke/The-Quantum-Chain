/-
name: APFSeeker_For_a_known_list_of_signs_there_is_a_hold_that_changes_just_one_chosen_reading_and_it_runs_exactly_when_that_reading_has_no_record_kept
title: For a known list of signs there is a hold that changes just one chosen reading, and it runs exactly when that reading has no record kept
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 oneBit, noDraw, permitted: a test of whether one contact is free.
note: P11 stays counted. The hold is chosen for a known candidate, and nothing here finds the signs.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_AHoldThatChangesJustOneReading
import Theorems.Thm_APFSeeker_The_raw_number_of_a_loaded_preparation_can_be_had_from_its_physical_class_alone_as_B01_has_it_before_any_question_is_chosen
import Definitions.Def_APFSeeker_ReadingTheRawNumberBackFromAPhysicalClass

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

theorem oneBit (v : Outs n) (i j : Rd n) :
    (probe v i).act v j = if j = i then !v j else v j := by
  obtain ⟨a,u⟩ := i
  obtain ⟨b,t⟩ := j
  by_cases same : b = a
  · subst b
    cases u <;> cases t <;> simp [probe, Hold.act, mono] <;>
      cases v (a,false) <;> cases v (a,true) <;> rfl
  · simp [probe, Hold.act, mono, same]

variable (m : Made)

theorem noDraw (v : Outs n) (i : Rd n) :
    resource n ⟨n,release v i⟩ = ∅ := rfl

theorem permitted (x : StM m n) (i : Rd n) :
    CtM m δ C n x ⟨n,release (visible m x) i⟩ ↔ i ∉ x.2 := by
  let H := lift (probe (visible m x) i)
  have turn : ∀ j, readAgainst (m.outs n (m.act n H x.1)) j =
      if j = i then !(visible m x j) else visible m x j := by
    intro j
    rw [m.acts, a_lifted_hold_acts_on_the_readings]
    exact oneBit (visible m x) i j
  constructor
  · rintro ⟨⟨y,z,⟨rfl,keep⟩,_⟩,_⟩ hi
    have fail := keep i hi
    change readAgainst (m.outs n (m.act n H x.1)) i = visible m x i at fail
    rw [turn,if_pos rfl] at fail
    cases e : visible m x i <;> simp [e] at fail
  · intro h
    refine ⟨⟨(m.act n H x.1,x.2),_,⟨rfl,?_⟩,rfl⟩,?_⟩
    · intro j hj
      exact (turn j).trans (if_neg (show j ≠ i by rintro rfl; exact h hj))
    · rw [noDraw]
      simp [calibration]

end Seeker.Raw375
