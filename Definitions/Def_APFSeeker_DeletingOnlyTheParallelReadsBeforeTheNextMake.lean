/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_DeletingOnlyTheParallelReadsBeforeTheNextMake
title: Two words differing only by the parallel reads before the first parallel make
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: Two words differing only by the parallel reads before the first parallel make. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_common_successful_word_using_the_address_reunites_the_receivers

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

def makes : {g h : Ctx} → Fr g h → Prop
  | _,_,.grid _ (.mkPair c p u) => TiedGrid.pairRec c p u = parallelKey
  | _,_,_ => False

def remakes : {g h : Ctx} → Word Fr g h → Prop
  | _,_,.nil _ => False
  | _,_,.cons f w => makes f ∨ remakes w

/-- Static deletion on typed words. The first parallel make and its entire tail stay literally fixed. -/
inductive Skip : {g k : Ctx} → Word Fr g k → Word Fr g k → Prop where
  | nil (g : Ctx) : Skip (.nil g) (.nil g)
  | drop {g k : Ctx} (f : Fr g g) {w v : Word Fr g k}
      (r : reads f) (t : Skip w v) : Skip (.cons f w) v
  | keep {g h k : Ctx} (f : Fr g h) {w v : Word Fr h k}
      (n : ¬ uses f) (t : Skip w v) : Skip (.cons f w) (.cons f v)
  | stop {g h k : Ctx} (f : Fr g h) (w : Word Fr h k) (p : makes f) :
      Skip (.cons f w) (.cons f w)

abbrev address : Rec gTwo := Sum.inl parallelKey

def can {g h : Ctx} (w : Word Fr g h) (x : St g) : Prop := ∃ z, Executes step w x z

noncomputable def runFrom (m : Memory) (q : Bool) {g : Ctx} (v : Word Fr gTwo g) :=
  (trial m q).append v

end Seeker.Before276
