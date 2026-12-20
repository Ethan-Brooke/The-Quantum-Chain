/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_TheTwoEarlierOffersAtTheReachedFirstFilter
title: The existing projected input and the independent choice of a home capture
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: The existing projected input and the independent choice of a home capture. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_exactly_one_guarded_request_and_independent_action_is_admitted_at_five
import Theorems.Thm_APFSeeker_the_two_whole_rooms_become_equal_on_the_same_six_address_continuation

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

def dark (F : JField) : Prop := ∀ p, low (swapJ (F p site)) = zeroJ.1

def afterOne (j : Joint2) : JField :=
  lapOne (tickFirst 0 (tickFirst 2 (selected j)))

def grab (q : Bool) (x : Room) := act (pickup q) (crossed x)
def lifted (q : Bool) (j : Joint2) := gainPair q (back (back j))
def given (r : D) := lifted false (packet r)
def value (r : D) := back (given r)
def field (r : D) := outputField (value r)

noncomputable def stem (m : Memory) : Room := atGate m true
noncomputable def next (m : Memory) (q : Bool) : Room := crossed (grab q (stem m))
noncomputable def finishAt (m : Memory) (q : Bool) := ready (next m q)

def firstPick (q : Bool) : W := carry.append (.single (pickup q))
noncomputable def prepare (m : Memory) (q : Bool) :=
  ((Witness271.launch m true).append (firstPick q)).append carry
noncomputable def trial (m : Memory) (q : Bool) := (prepare m q).append Coupling.trial
noncomputable def offer (m : Memory) (b : Bool) :=
  (((Witness271.launch m true).append (seedWord b)).append carry).append Coupling.trial
noncomputable def bill (q : Bool) := if q then paid true else four
noncomputable def amount (q : Bool) : NNReal := if q then 5 else 4
noncomputable def full (m : Memory) (q guard i : Bool) :=
  (trial m q).append (request guard i)
noncomputable def final (m : Memory) (q i : Bool) := target (finishAt m q) i

end Seeker.Prepare275
