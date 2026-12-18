/-
APF Foundation Ledger — private research, Seeker 285
name: APFSeeker_the_entire_raw_room_can_be_reconstructed_after_every_fixed_relative_drive
title: Exact raw reconstruction on every room, even away from rest
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 283 and 284 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: Exact raw reconstruction on every room, even away from rest. Supplied original world. No identification of an arbitrary admitted word with the occupant's required hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_RecoveringTheRawInputsOfEachOrdinaryRingCommand

set_option autoImplicit false

namespace Seeker.Raw285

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
open Seeker.Response284

theorem undoStep (b : Bool) (s : Room) : unwrap b (advance b s) = s := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · cases b <;> rfl
  · funext i
    cases b <;> fin_cases i <;> rfl
  · funext j
    cases b <;> fin_cases j <;> rfl

theorem rawRecovery (v : List Bool) (s : Room) : rewind v (finish v s) = s := by
  induction v generalizing s with
  | nil => rfl
  | cons b v ih => rw [finish,rewind,ih,undoStep]

theorem injective (v : List Bool) : Function.Injective (finish v) :=
  Function.LeftInverse.injective (rawRecovery v)

variable {C : NNReal} {hr : Respects C} {b : Bool} {w : LocalWord} {s : Room}

theorem oldBit (h : served C hr b w s (1,1)) (v : List Bool) :
    oldAnswer v (finish v (finish withdraw s)) = true ∧
    oldAnswer v (finish v (after 0 s)) = false ∧
    finish v (finish withdraw s) ≠ finish v (after 0 s) := by
  obtain ⟨x,y,_,_,_,_,ne⟩ := earlyPair h
  unfold oldAnswer
  rw [rawRecovery,rawRecovery,x.2.2.1,y.2.2.1]
  exact ⟨firstInput.2.2.1,firstInput.2.2.2,
    fun e => ne (congrArg (residual C) (injective v e))⟩

end Seeker.Raw285
