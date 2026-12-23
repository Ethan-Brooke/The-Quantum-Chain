/-
name: APFSeeker_TheLoadingWordWithItsReferenceLanes
title: The loading word with its reference lanes
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: lay, entry, layout, experiment, laterTest. And the part of the run that comes after it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheFixedListOfQuestionsAndItsAnswers
import Theorems.Thm_APFSeeker_A_fixed_list_of_twice_n_questions_tells_every_vector_from_every_other_and_the_finite_preparations_come_as_near_as_asked_to_each

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw374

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

/-- A physical prefix. The reference lanes are included. -/
def lay (g : ℕ) (o : Outs g) : Word Fr g g :=
  after [fromSeat o] (.nil _)

def entry (L : Members n) : Σ g : ℕ, Word Fr g g :=
  ⟨width L,lay (width L) (start L)⟩

def layout (L : Members n) : Σ g : ℕ, Outs g :=
  ⟨width L,start L⟩

def experiment (j : Rd n) (p : RawBatch n) (i : Rd n) :=
  group j [] (readList p) (testBatch j i)

def laterTest (L : Members n) := testWord (allRuns L) (marked (finish L))

end Seeker.Raw374
