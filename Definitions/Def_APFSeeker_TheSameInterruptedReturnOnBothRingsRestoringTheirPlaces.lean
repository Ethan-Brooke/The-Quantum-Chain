/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_TheSameInterruptedReturnOnBothRingsRestoringTheirPlaces
title: The same interrupted return on both rings with the places restored
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: The same interrupted return on both rings with the places restored. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_two_orders_of_the_common_knock_have_opposite_paid_gate_readings

set_option autoImplicit false

namespace Seeker.Orient283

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
open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

open Seeker.Reflection193 (flipRoom flipWord)

/-- Start with one complete knock. Then run the fixed interruption. -/
def cycleWord : LocalWord := (nativeWord 0).append flipWord

def cycleEnd (s : Room) := flipRoom (after 0 s)

def relative := true :: false :: false :: false :: false :: interrupt

/-- The second copy uses the same first-place operations via exchange.
    The second exchange restores the routing. -/
def uniformWord : LocalWord :=
  ((cycleWord.append exchangeWord).append cycleWord).append exchangeWord

def uniformEnd (s : Room) :=
  exchangeRoom (cycleEnd (exchangeRoom (cycleEnd s)))

def reversePair (p : Pair) : Pair := (-p.1,-p.2)

end Seeker.Orient283
