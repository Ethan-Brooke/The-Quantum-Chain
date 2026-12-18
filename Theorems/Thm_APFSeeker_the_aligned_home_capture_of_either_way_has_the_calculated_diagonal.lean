/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_the_aligned_home_capture_of_either_way_has_the_calculated_diagonal
title: Both six tick paths deliver the computed home joint and aligned capture
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: Both six tick paths deliver the computed home joint and aligned capture. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_second_way_can_execute_the_first_way_filter_in_transposed_coordinates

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

theorem liftValue (x : Room) (j : Joint2) (loc : x.1.2 = onlyAtJ site site j) (b : Bool) :
    (liftWay b x).1.2 site site = if b then back j else swapJ (back (swapJ j)) := by
  cases b
  · have p := secondField x
    rw [loc,flipPoint,Witness271.filterSlice _ (swapJ j) rfl] at p
    have q := congrFun (congrFun p site) site
    rw [Witness271.homeReturn,onlyAtJ,if_pos ⟨rfl,rfl⟩] at q
    exact congrArg swapJ q
  · change (crossed x).1.2 site site = back j
    rw [Witness271.crossingField,loc,Witness271.filterSlice _ j rfl,Witness271.homeReturn,
      onlyAtJ,if_pos ⟨rfl,rfl⟩]

theorem point (x : Room) (j : Joint2) (loc : x.1.2 = onlyAtJ site site j) (b : Bool) :
    (planted b x).1.2 = onlyAtJ site site (takeHome b j) := by
  change TwoWaysGrid.madePairF site b (liftWay b x).1.2 = _
  rw [TwoWaysGrid.madePairF,liftValue x j loc b]
  rfl

end Seeker.Request274
