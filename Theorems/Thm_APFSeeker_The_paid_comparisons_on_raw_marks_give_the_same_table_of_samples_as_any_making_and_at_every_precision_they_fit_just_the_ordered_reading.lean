/-
name: APFSeeker_The_paid_comparisons_on_raw_marks_give_the_same_table_of_samples_as_any_making_and_at_every_precision_they_fit_just_the_ordered_reading
title: The paid comparisons on raw marks give the same table of samples as any making, and at every precision they fit just the ordered reading
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 373 (Closet seeker/373), 23 December 2026, 14:33. The part that quotes the tree is left out and the module quoted is used in its place. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 paidMarks, sameSamples, allPairs: one merged run for each comparison.
note: P11 stays counted. The comparison count belongs to the question. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheTableOfSamplesFromRawMarksAndWhatFitsIt
import Theorems.Thm_APFSeeker_At_every_width_the_same_word_runs_on_rings_made_of_raw_marks_to_the_same_outputs_and_records_with_the_same_paid_futures_as_on_any_making
import Definitions.Def_APFSeeker_BatchesOfEndsMadeOfRawMarks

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

include hC in
theorem paidMarks (B : NNReal) (ok : 5 ≤ cap B gTwo) (j : Rd n)
    (w : List (RMove n)) (p e : RawBatch n) :
    let L := group j w (readList p) (readList e)
    CtM ofMarks δ C (width L) (seatM ofMarks (width L)) ⟨_,merged L⟩ ∧
    (∀ i : Rd (width L), CtM ofMarks δ C (width L) (seatM ofMarks (width L))
      ⟨_,(merged L).append (.single (.draw i))⟩ ↔ finish L i = true) ∧
    readBill δ j w p e = scoreOf (pulse B) δ j w (readList p) (readList e) :=
  Find372.paid ofMarks δ C hC B ok j w (readList p) (readList e)

include hC in
theorem sameSamples (m : Made) (j : Rd n) (w : List (RMove n)) :
    rawSamples δ C j w = samples m δ C j w := by
  have h (p : Batch n) : point ofMarks δ C j p = point m δ C j p := by
    simp only [point,bill_recovery ofMarks δ C hC,bill_recovery m δ C hC]
  have k (p e : RawBatch n) :
      readBill δ j w p e = compareAt m δ C j w (readList p) (readList e) :=
    Find372.one m δ C hC j w (readList p) (readList e)
  ext z
  constructor
  · rintro ⟨p,e,rfl⟩
    exact ⟨readList p,readList e,by rw [h,h,k]⟩
  · rintro ⟨p,e,rfl⟩
    obtain ⟨u,rfl⟩ := onto p
    obtain ⟨v,rfl⟩ := onto e
    exact ⟨u,v,by rw [h,h,k]⟩

include hC in
theorem allPairs (hd : 0 < δ) (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) (r : ℝ) :
    fits δ C j w x y r ↔ r = tally w x y := by
  rw [fits,sameSamples δ C hC ofMarks]
  exact graph ofMarks δ C hC hd j w x y r

end Seeker.Raw373
