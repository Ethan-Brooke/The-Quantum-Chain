/-
name: APFSeeker_TheAnswersThatRanWithBothSignsLeftOut
title: The answers that ran with both signs left out
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 374 (Closet seeker/374), 23 December 2026, 15:05. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Labels, labels, sumBits, fromLabels. Grouped as signal and reference.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheReadingsThatACompletedRowCertifies
import Theorems.Thm_APFSeeker_On_one_original_service_two_preparations_a_quarter_turn_apart_give_two_different_certified_readings_and_the_very_same_paid_futures_at_the_end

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

open Seeker.Guard374

open APFOne (InClass Respects)

open Astra.EmissionMultiplicity (source kept)

abbrev Labels := List (List Bool) × List (List Bool)

def labels (T : Table) (j : Rd n) (p : Batch n) (i : Rd n) : Labels :=
  (p.1.map (fun v => (checks T v (panel j i)).map (fun t => t.2.2)),
   (List.replicate p.2.val (high n)).map (fun v =>
      (checks T v (oneMatch j)).map (fun t => t.2.2)))

def sumBits (l : List Bool) : ℝ := (δ:ℝ) * (l.map (fun b => if b then (1:ℝ) else 0)).sum

def fromLabels (n : ℕ) (l : Labels) : ℝ :=
  (l.1.map fun a => sumBits δ a - (δ:ℝ) * n).sum / (l.2.map (sumBits δ)).sum

variable (B : NNReal) (hc : 1 ≤ B) (hr : Respects B)

end Seeker.Raw374
