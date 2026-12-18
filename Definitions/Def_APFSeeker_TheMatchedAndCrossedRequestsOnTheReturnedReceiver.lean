/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_TheMatchedAndCrossedRequestsOnTheReturnedReceiver
title: The requests with and without a positive read of their own prior contact
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: The requests with and without a positive read of their own prior contact. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TwoPriorRecordsFromOnePhysicalStart

set_option autoImplicit false

namespace Seeker.Request274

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

def approach (i : Bool) : Word Fr gTwo both :=
  if i then (Word.single parallelRead).append hops else hops.append (.single (check false false))

def response (i : Bool) : Word Fr both gTwo :=
  if i then ((front true).append close).append (returnFlight.append parallelTest)
  else (checkTwo false).append close

def target (x : Room) (i : Bool) :=
  if i then act parallelMake (backHome (endRoom (atFirst (joined x) true)))
  else endRoom (atSecond (joined x) false)

def request (guarded i : Bool) : W :=
  (if guarded then approach i else hops).append (response i)

noncomputable def whole (m : Memory) (b guarded i : Bool) :=
  (service m b).append (request guarded i)

noncomputable def unionKeys (b i : Bool) := insert (Sum.inl (bit i)) (paid b)
noncomputable def size (b i : Bool) : NNReal := if i = b then 5 else 6

end Seeker.Request274
