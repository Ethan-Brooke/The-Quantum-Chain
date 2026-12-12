/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_two_incoming_sides_of_the_prepared_home_joint_sum_to_the_native_signed_corner
title: The two incoming sides of the prepared home joint sum to the selected native corner
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33, the selected two-place tube at the original home and the exact matched preparation on both original launches.
status: Mathematical projections of the home joint on the same specified input.
statement: Run each of the two second-way input projections of the actual prepared home joint through the same six tube ticks. The selected signed outputs sum component by component to the native served reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_prepared_full_field_and_its_home_joint_return_the_same_corner_through_the_tube

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFOne APFOne.TubeJoint
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Match128 (prepared finished)
open Seeker.Corner126 (coords)

namespace Seeker.Tube128

theorem incomingSides (b : Bool) (m : Memory) :
    let J := (prepared b m).1.2 site site
    let answer := fun s => coords
      (runSecond TubeForm.tubeFormLinks (wordsAt site 2)
        (onlyAtJ site site (TwoWays.gainSecond s J)) site site)
      true (ctxSideAt site 2)
    (answer true, answer false) =
      (if b then ((0,-8),(-8,0)) else ((8,0),(0,-8))) ∧
    ((answer true).1 + (answer false).1, (answer true).2 + (answer false).2) =
      coords ((finished b m).1.2 site site) true (ctxSideAt site 2) := by
  dsimp only
  rw [Match128.preparedHome128,Match128.finishedField128]
  cases b <;> decide +kernel

end Seeker.Tube128
