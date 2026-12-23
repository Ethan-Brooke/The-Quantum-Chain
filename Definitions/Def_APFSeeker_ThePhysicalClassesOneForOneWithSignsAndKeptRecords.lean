/-
name: APFSeeker_ThePhysicalClassesOneForOneWithSignsAndKeptRecords
title: The physical classes one for one with signs and kept records
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: carrier. The reading of the row before, as an equivalence.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_AStateRawOnEveryReadingOfTheList
import Definitions.Def_APFSeeker_APhysicalClassReadAsItsRelativeSignsAndItsKeptRecords
import Theorems.Thm_APFSeeker_What_can_follow_a_state_of_the_rebuilt_occupant_is_fixed_by_the_relative_phases_of_its_rings_and_the_set_of_records_kept_and_fixes_both
import Theorems.Thm_APFSeeker_On_the_rebuilt_occupant_a_reading_has_no_side_exactly_when_its_record_is_not_kept_so_a_state_is_raw_on_every_reading_exactly_when_no_record_is_kept
import Theorems.Thm_APFSeeker_A_physical_class_of_the_rebuilt_occupant_is_read_without_picking_a_state_as_its_relative_signs_and_its_kept_records_and_each_such_pair_is_read_of_just_one_class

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

def carrier (h : ∀ g, δ * (2 * g : ℕ) ≤ C g) (g : ℕ) :
    PhysicalState (CtM m δ C g) ≃ Signs g × Finset (Rd g) :=
  Equiv.ofBijective _ (faithful δ C h m)

end Seeker.Raw375
