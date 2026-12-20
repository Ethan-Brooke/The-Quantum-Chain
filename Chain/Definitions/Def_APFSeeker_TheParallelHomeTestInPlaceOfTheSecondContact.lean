/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_TheParallelHomeTestInPlaceOfTheSecondContact
title: A parallel home make and read in place of the second way contact
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: A parallel home make and read in place of the second way contact. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_trial_has_one_uniform_positive_choice_at_the_same_whole_price

set_option autoImplicit false

namespace Seeker.Choice273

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
open Seeker.Witness271 (four five slot atGate matched)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Witness271 (back inlet serves bothOrders)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (completed reached front atFirst atSecond checkTwo contacts firstDone)

open Seeker.FieldLap130 (lap afterLap)
open APFPaper6.TwoWaysGrid (madeFirstF)

def firstTail (a : Bool) (F : JField) :=
  Home263.lapOne (tickFirst 0 (tickFirst 2
    (if a then madeFirstF (pos false) false F else F)))

def secondTail (F : JField) :=
  tickSecond 0 (tickSecond 2 (tickSecond 1 (tickSecond 0 (tickSecond 2 F))))

def scaleHome (v : Num4) : Num4 := ⟨4*v.x,-4*v.r,4*v.z,-4*v.y⟩

def backHome (x : Room) : Room := afterLap false (afterLap true x)
def parallelMake : Fr gTwo gTwo := .grid _ (.mkPair (0,0) site true)
def parallelRead : Fr gTwo gTwo := .grid _ (.rdPair (0,0) site true)
def parallelKey := TiedGrid.pairRec (0,0) site true
def parallelTest : W := .cons parallelMake (.single parallelRead)
def returnFlight : W := (lap true).append (lap false)
noncomputable def testBill : Finset (Rec gTwo) := insert (.inl parallelKey) four

noncomputable def route (m : Memory) (e a : Bool) : W :=
  (stop m e a).append (returnFlight.append parallelTest)

noncomputable def finalRoom (m : Memory) (e : Bool) : Room :=
  act parallelMake (backHome (closed m e true))

end Seeker.Choice273
