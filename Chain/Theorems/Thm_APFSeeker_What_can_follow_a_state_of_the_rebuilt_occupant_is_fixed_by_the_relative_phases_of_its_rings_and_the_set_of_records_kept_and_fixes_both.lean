/-
name: APFSeeker_What_can_follow_a_state_of_the_rebuilt_occupant_is_fixed_by_the_relative_phases_of_its_rings_and_the_set_of_records_kept_and_fixes_both
title: What can follow a state of the rebuilt occupant is fixed by the relative phases of its rings and the set of records kept, and fixes both
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 quot, full, criterion: and when the phases alone are enough on a set of states.
note: P11 stays counted.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_For_a_known_list_of_signs_there_is_a_hold_that_changes_just_one_chosen_reading_and_it_runs_exactly_when_that_reading_has_no_record_kept
import Definitions.Def_APFSeeker_AHoldThatChangesJustOneReading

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

variable (m : Made)

theorem quot (x y : StM m n) :
    physicalClass (CtM m δ C n) x = physicalClass (CtM m δ C n) y ↔
    CtM m δ C n x = CtM m δ C n y :=
  ⟨fun h => congrArg (Quot.lift (fun s => CtM m δ C n s) fun _ _ e => e) h,
   fun h => Quot.sound h⟩

include hC in
theorem full (x y : StM m n) :
    CtM m δ C n x = CtM m δ C n y ↔
      phases (visible m x) = phases (visible m y) ∧ x.2 = y.2 := by
  constructor
  · intro eq
    have e : visible m x = visible m y := funext fun i => each_reading_is_fixed m δ C hC n i x y eq
    refine ⟨congrArg phases e, ?_⟩
    ext i
    apply not_iff_not.mp
    rw [← permitted δ C m x i, ← permitted δ C m y i,eq,e]
  · rintro ⟨h,k⟩
    obtain ⟨a,u⟩ := x
    obtain ⟨b,v⟩ := y
    change u = v at k
    subst v
    exact (quot δ C m _ _).mp ((same_object_iff_read_alike m δ C hC n u a b).mpr
      (phases_tell_all h))

include hC in
theorem criterion (D : Set (StM m n)) :
    (∀ x ∈ D, ∀ y ∈ D, CtM m δ C n x = CtM m δ C n y ↔
        phases (visible m x) = phases (visible m y)) ↔
    (∀ x ∈ D, ∀ y ∈ D, visible m x = visible m y → x.2 = y.2) := by
  constructor
  · intro h x hx y hy eq
    exact ((full δ C hC m x y).mp ((h x hx y hy).mpr (congrArg phases eq))).2
  · intro h x hx y hy
    rw [full δ C hC m]
    exact ⟨And.left,fun eq => ⟨eq,h _ hx _ hy (phases_tell_all eq)⟩⟩

end Seeker.Raw375
