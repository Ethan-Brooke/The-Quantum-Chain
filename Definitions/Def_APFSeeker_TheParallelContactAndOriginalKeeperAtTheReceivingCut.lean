/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_TheParallelContactAndOriginalKeeperAtTheReceivingCut
title: The original flight up to the parallel make and two protocols at the reached room
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: The original flight up to the parallel make and two protocols at the reached room. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_DeletingOnlyTheParallelReadsBeforeTheNextMake

set_option autoImplicit false

namespace Seeker.Before276

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open APFOne.FieldContinuation (Tree answer terminal)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four slot back inlet carry crossed lower low)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Home263 (start toStart)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (front atFirst atSecond checkTwo firstDone)
open Seeker.Choice273 (parallelRead parallelMake parallelTest parallelKey backHome returnFlight)
open APFPaper6.TwoWays (Joint2)
open Seeker.FieldLap130 (lap afterLap)
open Seeker.TickOrbit101 (tick clock)
open Seeker.Witness271 (atGate selected stamp)
open Seeker.Request274 (base packet secondLow secondCarry secondCross liftWay pickup seedWord
  planted bit paid approach response target request)
open Seeker.Match128 (six)
open Seeker.RingTest (D)
open Seeker.Home263 (lapOne)
open TwoWaysGrid (madeFirstF pairOpen)
open Seeker.Prepare275 (reads uses requiresOld finishAt trial bill historyAt gap respects
  identical early late criterion reunite)
open Seeker.Prepare275 (amount full final)

def travel : W := hops.append (((front true).append close).append returnFlight)

noncomputable def incoming (m : Memory) (q : Bool) : Room :=
  backHome (endRoom (atFirst (joined (finishAt m q)) true))

def pairTail : W := parallelTest.append (pKeepTwo site).val.2

def contact (guarded : Bool) : W :=
  if guarded then .cons parallelRead pairTail else pairTail

def gridTail : Word TiedGrid.Fr (0,0) (0,0) :=
  .cons (.mkPair (0,0) site true)
    (.cons (.rdPair (0,0) site true) (.single (.rdPair (0,0) site false)))

def gridPart (guarded : Bool) : WordFrom TiedGrid.Fr (0,0) :=
  ⟨(0,0),if guarded then .cons (.rdPair (0,0) site true) gridTail else gridTail⟩

noncomputable def arrival (m : Memory) (q : Bool) := runFrom m q travel
noncomputable def receipt (m : Memory) (q r : Bool) :=
  (arrival m q).append (contact r)

noncomputable def result (m : Memory) := ServingMotion.finish (final m true true)
noncomputable def localSet : Finset (Rec gTwo) := insert address keys

end Seeker.Before276
