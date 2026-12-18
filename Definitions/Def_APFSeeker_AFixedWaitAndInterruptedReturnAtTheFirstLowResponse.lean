/-
APF Foundation Ledger — private research, Seeker 284
name: APFSeeker_AFixedWaitAndInterruptedReturnAtTheFirstLowResponse
title: A fixed return with a three-update wait and no change to the gate wiring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193 and 283 and the original joined world, wires, held pair and clock laps on master 9b8761aa.
statement: A fixed return with a three-update wait and no change to the gate wiring. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ThreeStartsForTheWithdrawnSignAndTheirFiniteTransitionCertificate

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

def waitThree : List Bool := [false,false,false]

def back : List Bool := waitThree ++ relative

def afterLow := play withdraw (held 3)

def readFirst : LocalWord := readCell (.inr (Timed150.j 0 0))

def readSecond : LocalWord := readCell (.inr (Timed150.j 0 1))

def lowFirst (w : LocalWord) := (w.append (program withdraw)).append (program back)

def lowLast (w : LocalWord) := (w.append (program back)).append (program withdraw)

def beforeEnd (s : Room) := finish back (finish withdraw s)

def afterEnd (s : Room) := finish withdraw (finish back s)

end Seeker.Response284
