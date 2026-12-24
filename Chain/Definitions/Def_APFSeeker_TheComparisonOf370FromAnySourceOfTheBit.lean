/-
name: APFSeeker_TheComparisonOf370FromAnySourceOfTheBit
title: The comparison of 370 from any source of the bit
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 371 (Closet seeker/371), 23 December 2026, 13:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: guardBit, measure, coordinates, standard, scoreOf, fitsAt. Its coordinates, its reference and its score.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSeeker_the_completed_prices_force_the_ordered_reading_on_every_matrix_without_an_endpoint_law
import Definitions.Def_APFSeeker_TheComparisonOf370FromOriginalLaunches
import Definitions.Def_APFSeeker_AlikeWithTheEmptyControlInEveryPaidWord
import Definitions.Def_APFSeeker_AgreementToldByWhichGuardRuns
import Theorems.Thm_APFSeeker_From_such_launches_come_the_coordinates_the_reference_and_the_comparison_of_370_and_at_every_precision_just_one_reading_fits_them
import Theorems.Thm_APFSeeker_Two_present_signs_have_the_paid_futures_of_two_empty_seats_exactly_when_they_are_opposed_so_any_label_that_is_right_about_the_empty_one_gives_the_same_bit
import Theorems.Thm_APFSeeker_Which_of_the_five_guards_of_035_can_run_tells_agreement_at_three_units_and_the_room_put_back_keeps_no_mark_of_it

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

open scoped Classical

variable {n : ℕ} (C : NNReal) (hc : 1 ≤ C) (hr : APFOne.Respects C)

/-- Admission label only, before any spatial port is purchased. -/
def guardBit (x y : Bool) : ℝ := if active C (seat x) (seat y) then 1 else 0

variable (G : Bool → Bool → ℝ) (δ : NNReal)

def measure (p : Outs n) (w : List (RMove n)) (e : Outs n) : ℝ :=
  (δ : ℝ) * ∑ i : Rd n, G (doneTo (holdsOf w) p i) (e i)

def coordinates (j : Rd n) (p : Batch n) : Fin n → ℂ :=
  ((p.2.val : ℝ)⁻¹) • asNumber (reconstruct δ j fun i =>
    (p.1.map fun u => measure G δ u [] (panel j i) - (δ : ℝ) * n).sum)

def standard (j : Rd n) (p e : Batch n) : ℝ :=
  ((List.replicate e.2.val (oneMatch j)).map fun b =>
    ((List.replicate p.2.val (high n)).map fun a => measure G δ a [] b).sum).sum

def scoreOf (j : Rd n) (w : List (RMove n)) (p e : Batch n) : ℝ :=
  ((e.1.map fun v => (p.1.map fun u => measure G δ u w v - (δ : ℝ) * n).sum).sum) /
    standard G δ j p e

def fitsAt (j : Rd n) (w : List (RMove n)) (x y : Fin n → ℂ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p e : Batch n, dist x (coordinates G δ j p) < ε ∧
    dist y (coordinates G δ j e) < ε ∧ |r - scoreOf G δ j w p e| < ε

variable (m : Made) (K : ℕ → NNReal) (hK : ∀ g, δ * (2 * g : ℕ) ≤ K g) (hd : 0 < δ)

variable (obs : ∀ x y, G x y = intensity (seat x) (seat y))

include obs hK

include hd m

end Seeker.Link371
