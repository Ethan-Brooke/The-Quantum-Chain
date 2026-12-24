/-
name: APFSeeker_AStateRawOnEveryReadingOfTheList
title: A state raw on every reading of the list
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 375, record 250 and the physical carrier (Closet seeker/375), 23 December 2026, 15:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: accepts, taskRead, raw. And when a kept record allows a state.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_ReadingTheRawNumberBackFromAPhysicalClass
import Theorems.Thm_APFSeeker_The_raw_number_of_a_loaded_preparation_can_be_had_from_its_physical_class_alone_as_B01_has_it_before_any_question_is_chosen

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

/-- A book entry at an output is the positive requirement for its actual task. -/
def accepts (h : ∀ g, δ * (2 * g : ℕ) ≤ C g) (i : Rd n) (s : StM m n) :=
  allowsMarked (tkM m δ C h n i) s

def taskRead (h : ∀ g, δ * (2 * g : ℕ) ≤ C g) (t : TkM m δ C h n) (s : StM m n) :=
  t.1 (physicalClass (CtM m δ C n) s)

/-- All the carried tasks, with their original B02 quantification over possible states. -/
def raw (h : ∀ g, δ * (2 * g : ℕ) ≤ C g) (s : StM m n) :=
  ∀ t ∈ (occupantM m δ C h n).carried,
    NoSide (taskRead δ C m h) (accepts δ C m h) s.2 t

end Seeker.Raw375
