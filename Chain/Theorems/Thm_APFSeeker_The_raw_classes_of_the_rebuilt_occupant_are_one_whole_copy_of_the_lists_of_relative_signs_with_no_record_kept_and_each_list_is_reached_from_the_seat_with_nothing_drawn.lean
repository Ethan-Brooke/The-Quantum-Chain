/-
name: APFSeeker_The_raw_classes_of_the_rebuilt_occupant_are_one_whole_copy_of_the_lists_of_relative_signs_with_no_record_kept_and_each_list_is_reached_from_the_seat_with_nothing_drawn
title: The raw classes of the rebuilt occupant are one whole copy of the lists of relative signs, with no record kept, and each list is reached from the seat with nothing drawn
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 onRaw, exactRaw, reach: raw on every reading of the list.
note: P11 stays counted.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_ThePhysicalClassesOneForOneWithSignsAndKeptRecords
import Theorems.Thm_APFSeeker_What_can_follow_a_state_of_the_rebuilt_occupant_is_fixed_by_the_relative_phases_of_its_rings_and_the_set_of_records_kept_and_fixes_both
import Theorems.Thm_APFSeeker_On_the_rebuilt_occupant_a_reading_has_no_side_exactly_when_its_record_is_not_kept_so_a_state_is_raw_on_every_reading_exactly_when_no_record_is_kept
import Theorems.Thm_APFSeeker_A_physical_class_of_the_rebuilt_occupant_is_read_without_picking_a_state_as_its_relative_signs_and_its_kept_records_and_each_such_pair_is_read_of_just_one_class
import Definitions.Def_APFSeeker_AStateRawOnEveryReadingOfTheList
import Definitions.Def_APFSeeker_APhysicalClassReadAsItsRelativeSignsAndItsKeptRecords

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

/-- The raw part is precisely one entire copy of the relative signs. -/
theorem onRaw (s : StM m n) :
    raw δ C m hC s ↔
      carrier δ C m hC n (physicalClass (CtM m δ C n) s) =
        (⟨phases (visible m s),visible m s,rfl⟩,∅) := by
  rw [rawIff]
  exact ⟨fun e => Prod.ext rfl e,fun e => congrArg Prod.snd e⟩

theorem exactRaw {x y : StM m n} (hx : raw δ C m hC x) (hy : raw δ C m hC y) :
    CtM m δ C n x = CtM m δ C n y ↔
      phases (visible m x) = phases (visible m y) := by
  rw [full δ C hC m, (rawIff δ C hC m x).mp hx, (rawIff δ C hC m y).mp hy, eq_self, and_true]

/-- These really are reachable raw classes from the common seat. -/
theorem reach (z : Signs n) :
    ∃ v : Outs n, ∃ x : StM m n,
      Executes (stepM m) (lay n v) (seatM m n) x ∧
      CtM m δ C n (seatM m n) ⟨n,lay n v⟩ ∧
      resource n ⟨n,lay n v⟩ = ∅ ∧ raw δ C m hC x ∧
      carrier δ C m hC n (physicalClass (CtM m δ C n) x) = (z,∅) := by
  obtain ⟨_,v,rfl⟩ := z
  obtain ⟨u,b,r,go⟩ := holds_run m [fromSeat v] (seatM m n) rfl
  have run : Executes (stepM m) (lay n v) (seatM m n) u := go (.nil _) u rfl
  have low : resource n ⟨n,lay n v⟩ = ∅ := rfl
  have rd : visible m u = v := by
    unfold visible
    rw [r,show readAgainst (m.outs n (seatM m n).1) =
      fun _ => true from funext (seatM_reads m n)]
    exact every_reading_is_reached_from_the_seat _
  refine ⟨v,u,run,⟨⟨_,run⟩,?_⟩,low,(rawIff δ C hC m u).mpr b,
    Prod.ext (Subtype.ext (congrArg phases rd)) b⟩
  rw [low]
  simp [calibration]

end Seeker.Raw375
