/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_TheFirstUseOfTheEarlyParallelEntryInAContinuation
title: A test on native words for reading the parallel key before any making of it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: A test on native words for reading the parallel key before any making of it. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoEarlierOffersAtTheReachedFirstFilter

set_option autoImplicit false

namespace Seeker.Prepare275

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

def differing {g : Ctx} (x y : St g) : Prop :=
  x.1.2 = y.1.2 ∧ x.2 = y.2 ∧ x.1.1 parallelKey = true ∧ y.1.1 parallelKey = false ∧
  ∀ k, k ≠ parallelKey → x.1.1 k = y.1.1 k

def reads : {g h : Ctx} → Fr g h → Prop
  | _,_,.grid _ (.rdPair c p u) => TiedGrid.pairRec c p u = parallelKey
  | _,_,_ => False

def uses {g h : Ctx} (f : Fr g h) : Prop :=
  Sum.inl parallelKey ∈ keptFrag gTwo g h f

def requiresOld : {g h : Ctx} → Word Fr g h → Prop
  | _,_,.nil _ => False
  | _,_,.cons f w => reads f ∨ (¬ uses f ∧ requiresOld w)

end Seeker.Prepare275
