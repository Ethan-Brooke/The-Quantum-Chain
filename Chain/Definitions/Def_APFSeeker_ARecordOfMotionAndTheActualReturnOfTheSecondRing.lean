/-
APF Foundation Ledger — private research, Seeker 289
name: APFSeeker_ARecordOfMotionAndTheActualReturnOfTheSecondRing
title: A fixed contact and a common return on the original paid receiver
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 287 and 288 and the original served pair on master da0bafbd.
statement: A fixed contact and a common return on the original paid receiver. Supplied original world. The later responses are offered words. A raw expression is not a paid reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_receiver_can_remember_whether_any_knock_occurred_at_the_three_key_price

set_option autoImplicit false

namespace Seeker.Raw289

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Interface149 (eight input)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Cells151 (residual readCell)
open Seeker.Frame194 Seeker.Axes277
open APFPaper6
open APFOccupant.RingWordsSpread (RMove)
open APFOccupant.RingWords (knockAtCtx permCtx)
open APFPaper5.K2 (IsAdmittedReverse IsHoldWord)
open APFMark.Inside (twoModulators Wire runWire drawCell sideAt)
open Seeker.Way278 (Distinction)
open Seeker.Contact (Memory)
open Seeker.Source279
open Seeker.Domain089 (context89)
open Seeker.Withdraw191 (joined sameFuture)
open APFSib.MobiusOccupant.OwnSteps (ownStep ownStepCtx)
open Seeker.Split150 (tick)
open Seeker.Setting282 (common)
open Seeker.Orient283
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)
open Seeker.Response284 Seeker.Raw286 Seeker.Raw287 Seeker.Raw288

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}
variable {r u : Stage} {p q : Fin 4}

/-- Count actual feedback events. An idle update makes no feedback. -/
def knocks : List Bool → ℕ
  | [] => 0
  | c::t => knocks t + if c then 1 else 0

def loop4 : List Bool := [true,true,true,true]

/-- Match the sixteen source updates with the same listening contact. -/
def quiet16 : List Bool := List.replicate 16 false

/-- Three ordinary knocks on the partner only. -/
def closeW : LocalWord :=
  ((nativeWord 1).append (nativeWord 1)).append (nativeWord 1)

def closeAt (x : Room) : Room := after 1 (after 1 (after 1 x))

/-- The same extension can follow motion with its successful read, or waiting.
It contains no setting, clear or selection of a branch. -/
def finishW : LocalWord := ((history true loop4).append positive).append closeW

def finishAt (x : Room) : Room := closeAt (doneAt true loop4 x)

/-- The depth is a property of the stored expression, with no read command assumed. -/
noncomputable def rawDepth (z : Room) : ℕ := sizeOf (z.2.2 0)

end Seeker.Raw289
