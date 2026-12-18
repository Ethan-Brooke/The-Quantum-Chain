/-
APF Foundation Ledger — private research, Seeker 284
name: APFSeeker_TheOriginalCutAtAnArbitraryIntermediateStageOfOneRing
title: A charged cut with the second ring held at one and the first ring at any stage
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193 and 283 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: A charged cut with the second ring held at one and the first ring at any stage. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_AFixedWaitAndInterruptedReturnAtTheFirstLowResponse

set_option autoImplicit false

namespace Seeker.Response284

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

def cut (C : NNReal) (hr : Respects C) (b : Bool)
    (w : LocalWord) (s : Room) (r : Stage) : Prop :=
  Complete C hr b w s ∧ (∀ i, value (s.2.1 i) = true) ∧
    context89 s.2 0 = r ∧ context89 s.2 1 = held 1

def left (w : LocalWord) (v : List Bool) : LocalWord :=
  (w.append (program withdraw)).append (program v)

def right (w : LocalWord) (v : List Bool) : LocalWord :=
  (w.append (program v)).append (program withdraw)

def control (w : LocalWord) (v : List Bool) : LocalWord :=
  (w.append (nativeWord 0)).append (program v)

end Seeker.Response284
