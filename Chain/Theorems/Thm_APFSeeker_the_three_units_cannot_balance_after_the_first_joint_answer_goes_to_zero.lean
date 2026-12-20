/-
APF Foundation Ledger — private research, Seeker 307
name: APFSeeker_the_three_units_cannot_balance_after_the_first_joint_answer_goes_to_zero
title: One Gaussian unit cannot equal the sum of two Gaussian units
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, records 154, 159, 202, B01, B06, master a920f54, compact 097 and 305.
statement: One Gaussian unit cannot equal the sum of two Gaussian units. The specified receiver and observation concern the accepted 097 preparation. General physical actions and partial grid domains remain separate.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheReversibleSwitchAtTheFiveOriginalJointFinishes

set_option autoImplicit false

namespace Seeker.Persistence307
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFOne.ReturnTest APFOne.TurnWriter
open APFMark.Inside (Wire twoModulators runWire sideAt)
open APFOccupant.AnyRings APFOccupant.Sum508
open Seeker.RingTest (D J rev)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97 bits97 raw97 read97)
open Seeker.Groups097 (family97 group97 sum97)
open Seeker.Kin097 (testedAt97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
open Seeker.Trial150 (LocalWord)
open Seeker.Return304 (instruction push runOne)
open Seeker.Physical305
open Seeker.Original097 (joint97)
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)

private theorem oddTotal (u : GaussianIntˣ) :
    ((u : GaussianInt).re + (u : GaussianInt).im) % 2 = 1 := by
  let z : GaussianInt := u
  have h := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mpr u.isUnit
  rw [Zsqrtd.norm_def] at h
  have lo : -1 ≤ z.re := by nlinarith [sq_nonneg z.im]
  have hi : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
  have left : -1 ≤ z.im := by nlinarith [sq_nonneg z.re]
  have right : z.im ≤ 1 := by nlinarith [sq_nonneg z.re]
  change (z.re + z.im) % 2 = 1
  interval_cases z.re <;> interval_cases z.im <;> norm_num at *

theorem threeUnits (p q r : GaussianIntˣ) :
    (p : GaussianInt) ≠ (q : GaussianInt) + (r : GaussianInt) := by
  intro eq
  have t := oddTotal p
  rw [eq] at t
  change ((q : GaussianInt).re + (r : GaussianInt).re +
    ((q : GaussianInt).im + (r : GaussianInt).im)) % 2 = 1 at t
  have a1 := oddTotal q
  have a2 := oddTotal r
  omega

end Seeker.Persistence307
