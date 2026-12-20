/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_TwoPriorRecordsFromOnePhysicalStart
title: Two contacts before a single common service from the same physical start
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: Two contacts before a single common service from the same physical start. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_budget_can_require_opposite_choices_on_the_same_preparation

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

def flip (F : JField) : JField := fun p q => swapJ (F q p)
def secondLow : Fr (clock .second) (clock .second) :=
  .grid _ (.mk (0,1) false (pos false) false)

def secondCarry : W :=
  .cons (tick .first) (.cons secondLow (.cons (tick .second) (.cons (tick .third) (lap false))))

def secondCross (x : Room) : Room :=
  afterLap false (act (tick .third) (act (tick .second) (act secondLow (act (tick .first) x))))

def liftWay (b : Bool) (x : Room) : Room := if b then crossed x else secondCross x
def pickup (b : Bool) : Fr gTwo gTwo := .grid _ (.mkPair (0,0) site b)
def seedWord (b : Bool) : W := (if b then carry else secondCarry).append (.single (pickup b))
def planted (b : Bool) (x : Room) : Room := act (pickup b) (liftWay b x)

def takeHome (b : Bool) (j : Joint2) : Joint2 :=
  gainPair b (if b then back j else swapJ (back (swapJ j)))

def common (j : Joint2) : Joint2 := back (takeHome false j)
def bit (b : Bool) : TiedGrid.Rc := if b then parallelKey else entry false false
noncomputable def paid (b : Bool) : Finset (Rec gTwo) := insert (.inl (bit b)) four

noncomputable def base (m : Memory) := start m true true
noncomputable def gate (m : Memory) (b : Bool) := crossed (planted b (base m))
noncomputable def sourceWord (m : Memory) (b : Bool) :=
  ((toStart m true true).append (seedWord b)).append carry
noncomputable def service (m : Memory) (b : Bool) := (sourceWord m b).append Coupling.trial
noncomputable def served (m : Memory) (b : Bool) := ready (gate m b)

def packet (r : RingTest.D) := inlet r true
def returned (r : RingTest.D) := outputField (common (packet r))

end Seeker.Request274
