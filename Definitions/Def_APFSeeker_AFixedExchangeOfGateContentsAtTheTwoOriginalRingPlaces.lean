/-
APF Foundation Ledger — private research, Seeker 283
name: APFSeeker_AFixedExchangeOfGateContentsAtTheTwoOriginalRingPlaces
title: One fixed wire exchanges gate contents in each ring leaving feedback and listed cells in place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 193, 281 and 282 and the original joined world, wires, held pair and clock laps on master 92c707b6.
statement: One fixed wire exchanges gate contents in each ring leaving feedback and listed cells in place. On the supplied held pair, with the original paid prefix. No identification of a physical word with a passive frame change.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_identical_local_returns_on_both_rings_fix_the_origin_and_restore_every_profile_on_repetition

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

def slots : Fin 18 → Fin 18 := ![0,1,6,8,7,5,2,4,3,9,10,15,17,16,14,11,13,12]

def exchangeGate : Fin 8 → Fin 8 := ![0,5,7,6,4,1,3,2]

def inside : Wire twoModulators.dims :=
  (fun i => .var i.val,fun j => .var (2 + (slots j).val))

def insideWord : LocalWord := .single (.marks (0,0) (.wire twoModulators inside))

def insideEnd (s : Room) : Room := (s.1,s.2.1,fun i => s.2.2 (slots i))

def reorder (z : Fin 8 → Fin 8) (r : Stage) : Stage :=
  (r.1,fun i => r.2 (z i))

end Seeker.Orient283
