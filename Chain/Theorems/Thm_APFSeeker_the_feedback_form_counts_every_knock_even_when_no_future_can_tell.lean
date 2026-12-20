/-
APF Foundation Ledger — private research, Seeker 289
name: APFSeeker_the_feedback_form_counts_every_knock_even_when_no_future_can_tell
title: The first drive grows by one crossing per knock under either contact setting
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 287 and 288 and the original served pair on master da0bafbd.
statement: The first drive grows by one crossing per knock under either contact setting. Supplied original world. The later responses are offered words. A raw expression is not a paid reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ARecordOfMotionAndTheActualReturnOfTheSecondRing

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

theorem sizeCross (z : Form) : sizeOf (Form.cross z) = 1 + sizeOf z := by rfl

theorem levelOne (a c : Bool) (z : Room) :
    rawDepth (blockEnd a z c) = rawDepth z + if c then 1 else 0 := by
  cases c
  · rfl
  · change sizeOf (Form.cross (z.2.2 0)) = sizeOf (z.2.2 0) + 1
    rw [sizeCross,add_comm]

theorem fullDepth (a : Bool) (t : List Bool) (z : Room) :
    rawDepth (doneAt a t z) = rawDepth z + knocks t := by
  induction t generalizing z with
  | nil => rfl
  | cons c t ih =>
    rw [doneAt,ih,levelOne,knocks,add_assoc,add_comm (knocks t)]

theorem unchanged (z : Room) :
    rawDepth (closeAt z) = rawDepth z ∧ (closeAt z).1 = z.1 := ⟨rfl,rfl⟩

theorem finishDepth (z : Room) :
    rawDepth (finishAt z) = rawDepth z + 4 ∧ (finishAt z).1 = z.1 := by
  have k := unchanged (doneAt true loop4 z)
  exact ⟨k.1.trans (fullDepth true loop4 z),k.2.trans (identicalSource z true loop4).2⟩

theorem sizeSeparates (a d : Bool) (u t : List Bool) (s : Room) :
    rawDepth (doneAt a t s) = rawDepth (doneAt d u s) ↔ knocks t = knocks u := by
  rw [fullDepth,fullDepth,Nat.add_right_inj]

end Seeker.Raw289
