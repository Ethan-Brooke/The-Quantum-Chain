/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_the_two_preparations_leave_the_identical_whole_gate_field
title: The common six ticks give equal entire grids and identical mark memories
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: The common six ticks give equal entire grids and identical mark memories. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_launch_and_both_new_contacts_are_actual_executed_words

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

theorem merge (m : Memory) (b : Bool) :
    let j := packet (reference m)
    Executes step (sourceWord m b) (src m) (gate m b) ∧
    (gate m b).1.2 = Home263.lapOne (tickFirst 0 (tickFirst 2
      (Witness271.selected (takeHome false j)))) ∧
    (gate m b).2 = (base m).2 ∧
    (gate m b).1.2 site = onlyAtJ site site (common j) site := by
  intro j
  have loc := point _ _ (loaded m) b
  obtain ⟨_,_,_,eq,nz,_⟩ := numeric (reference m) b
  have en := filterRun (planted b (base m)) (by
    rw [loc,onlyAtJ,if_pos ⟨rfl,rfl⟩]
    exact nz)
  have sel : Witness271.selected (takeHome b j) = Witness271.selected (takeHome false j) := by
    unfold Witness271.selected
    rw [show low (takeHome b j) = low (takeHome false j) from eq]
  have out : (gate m b).1.2 = Home263.lapOne (tickFirst 0 (tickFirst 2
      (Witness271.selected (takeHome false j)))) := by
    rw [gate,Witness271.crossingField,loc,Witness271.filterSlice _ _ rfl,sel]
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
    ⟨_,Home263.toLaunch m true true,seedRun m b⟩,en⟩,out,?_,?_⟩
  · cases b <;> rfl
  · rw [out,Witness271.homeReturn]
    rfl

end Seeker.Request274
