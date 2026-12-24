/-
name: APFSeeker_TheTableOfSamplesFromRawMarksAndWhatFitsIt
title: The table of samples from raw marks and what fits it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 373 (Closet seeker/373), 23 December 2026, 14:33. The part that quotes the tree is left out and the module quoted is used in its place. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: readBill, rawSamples, fits. One merged run for each entry.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_BatchesOfEndsMadeOfRawMarks
import Theorems.Thm_APFSeeker_At_every_width_the_same_word_runs_on_rings_made_of_raw_marks_to_the_same_outputs_and_records_with_the_same_paid_futures_as_on_any_making

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw373

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g)

/-- The reading of the single merged run. The comparison counts belong to the question. -/
def readBill (j : Rd n) (w : List (RMove n)) (p e : RawBatch n) : ℝ :=
  let L := group j w (readList p) (readList e)
  decode δ n (p.2.val * e.2.val) (width L) (price δ L)

/-- Raw endpoints suffice to present precisely the finite table for ANY making. -/
def rawSamples (j : Rd n) (w : List (RMove n)) : Set (Triple n) :=
  {t | ∃ p e : RawBatch n, t = ((point ofMarks δ C j (readList p),
    point ofMarks δ C j (readList e)), readBill δ j w p e)}

def fits (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) (r : ℝ) : Prop :=
  ((x,y),r) ∈ closure (rawSamples δ C j w)

end Seeker.Raw373
