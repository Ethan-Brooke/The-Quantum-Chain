/-
name: APFSeeker_TheComparisonOf370FromOriginalLaunches
title: The comparison of 370 from original launches
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 371 (Closet seeker/371), 23 December 2026, 13:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: display, scale, reading, covers. Signal and reference each from launches of their own.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_disputed_pair_has_an_exact_billed_test_with_eight_preparations_and_twenty_four_tests
import Definitions.Def_APFSeeker_TheBillOfOneLaunchForEachOutput
import Theorems.Thm_APFSeeker_One_original_launch_for_each_output_costs_five_units_and_one_more_for_each_match_and_what_is_over_the_five_is_the_greatest_draw_of_the_rebuilt_run

set_option autoImplicit false

noncomputable section

namespace Seeker.Link371

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370

open APFOne (gTwo cap)

variable {n : ℕ} (C δ : NNReal)

/-- Use independent B06 receipts for all signal and reference comparisons. -/
def display (j : Rd n) (p : Batch n) : Fin n → ℂ :=
  ((p.2.val : ℝ)⁻¹) • asNumber (reconstruct δ j fun i =>
    (p.1.map fun u => excess C δ u [] (panel j i) - (δ : ℝ) * n).sum)

def scale (j : Rd n) (p e : Batch n) : ℝ :=
  ((List.replicate e.2.val (oneMatch j)).map fun b =>
    ((List.replicate p.2.val (high n)).map fun a => excess C δ a [] b).sum).sum

def reading (j : Rd n) (w : List (RMove n)) (p e : Batch n) : ℝ :=
  ((e.1.map fun v => (p.1.map fun u => excess C δ u w v - (δ : ℝ) * n).sum).sum) /
    scale C δ j p e

def covers (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p e : Batch n, dist x (display C δ j p) < ε ∧
    dist y (display C δ j e) < ε ∧ |r - reading C δ j w p e| < ε

variable (hc : 1 ≤ C) (hr : APFOne.Respects C) (ok : 6 ≤ cap C gTwo)

variable (m : Made) (K : ℕ → NNReal) (hK : ∀ g, δ * (2 * g : ℕ) ≤ K g) (hd : 0 < δ)

include hc hr ok m hK

include hd

end Seeker.Link371
