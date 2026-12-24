/-
name: APFSeeker_On_the_rebuilt_occupant_a_reading_has_no_side_exactly_when_its_record_is_not_kept_so_a_state_is_raw_on_every_reading_exactly_when_no_record_is_kept
title: On the rebuilt occupant a reading has no side exactly when its record is not kept, so a state is raw on every reading exactly when no record is kept
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 noSideAt, rawIff: by B02 as it is ruled, on every reading of the list.
note: P11 stays counted.  No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_AStateRawOnEveryReadingOfTheList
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

open APFSib.K1Finish

variable (m : Made)

theorem noSideAt (K : Finset (Rd n)) (i : Rd n) :
    NoSide (taskRead δ C m hC) (accepts δ C m hC) K (tkM m δ C hC n i) ↔ i ∉ K := by
  constructor
  · rintro ⟨_,y,hy,f⟩ hi
    have t : taskRead δ C m hC (tkM m δ C hC n i) y = true := hy i hi
    exact Bool.noConfusion (f.symm.trans t)
  · intro absent
    obtain ⟨a,_,u⟩ := every_combination m n (high n)
    obtain ⟨b,_,v⟩ := every_combination m n (fun j => decide (j ∈ K))
    refine ⟨⟨(a,K),?_,?_⟩,⟨(b,K),?_,?_⟩⟩
    · intro j _
      exact congrFun u j
    · exact congrFun u i
    · intro j h
      exact (congrFun v j).trans (decide_eq_true h)
    · exact (congrFun v i).trans (decide_eq_false absent)

theorem rawIff (s : StM m n) : raw δ C m hC s ↔ s.2 = ∅ := by
  constructor
  · intro all
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i
    exact (noSideAt δ C hC m s.2 i).mp (all _ ((none_is_left_out m δ C hC n).1 _))
  · intro e t _
    rw [← tkM_nmM m δ C hC t, noSideAt, e]
    exact Finset.notMem_empty _

end Seeker.Raw375
