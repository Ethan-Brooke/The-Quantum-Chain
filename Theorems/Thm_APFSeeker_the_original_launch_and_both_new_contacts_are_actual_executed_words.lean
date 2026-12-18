/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_the_original_launch_and_both_new_contacts_are_actual_executed_words
title: Both preparations run on the very same incoming room
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: Both preparations run on the very same incoming room. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_aligned_home_capture_of_either_way_has_the_calculated_diagonal
import Theorems.Thm_APFSeeker_both_preparation_filters_are_open_on_the_same_original_input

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

theorem loaded (m : Memory) :
    (base m).1.2 = onlyAtJ site site (packet (reference m)) := by
  change TwoWaysGrid.madePairF site false (Home263.aim m true).1.2 = _
  rw [TwoWaysGrid.madePairF, Home263.center, Raw267.actualRows]
  rfl

theorem filterRun (x : Room) (go : low (x.1.2 site site) ≠ zeroJ.1) :
    Executes step carry x (crossed x) :=
  ⟨_,⟨trivial,rfl⟩,_,⟨Witness271.openLow x go,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
    _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩

theorem seedRun (m : Memory) (b : Bool) :
    Executes step (seedWord b) (base m) (planted b (base m)) := by
  have loc := loaded m
  have t : (base m).1.2 site site = packet (reference m) := by
    rw [loc,onlyAtJ,if_pos ⟨rfl,rfl⟩]
  obtain ⟨l,r,a,_⟩ := numeric (reference m) b
  have h : runs (pickup b) (liftWay b (base m)) := by
    change TwoWaysGrid.gainPair b ((liftWay b (base m)).1.2 site site) ≠ zeroJ
    rw [liftValue _ _ loc]
    exact a
  refine (executes_append step _ _ _ _).mpr ⟨_,?_,_,⟨h,rfl⟩,rfl⟩
  cases b
  · have go := secondOpen (base m) (by rw [t]; exact r)
    exact ⟨_,⟨trivial,rfl⟩,_,⟨go,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
      _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  · exact filterRun (base m) (by rw [t]; exact l)

end Seeker.Request274
