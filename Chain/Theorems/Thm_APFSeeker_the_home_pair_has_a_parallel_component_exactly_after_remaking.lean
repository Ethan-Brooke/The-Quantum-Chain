/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_home_pair_has_a_parallel_component_exactly_after_remaking
title: The parallel pair at home opens exactly after the first way was remade
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: The parallel pair at home opens exactly after the first way was remade. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_moving_the_second_clock_past_first_way_ticks_and_makes_preserves_the_field
import Theorems.Thm_APFSeeker_two_laps_recover_the_unscaled_home_values_of_each_way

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

open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (pairOpen)
open Seeker.Witness271 (filterSlice homeReturn)

theorem location (a : Bool) (j : Joint2) :
    let K := if a then back j else (scaleHome j.1,scaleHome j.2)
    secondTail (tickSecond 1 (firstTail a (tickFirst 1 (onlyAtJ site site j)))) site site =
      (scaleHome K.1,scaleHome K.2) := by
  intro K
  apply lastHome _ K
  cases a
  · exact plainHome j
  · simp only [firstTail,if_true,filterSlice _ j rfl]
    exact homeReturn j

theorem answerAt (r : RingTest.D) (e a : Bool) :
    let F := outputField (back (inlet r e))
    pairOpen true (secondTail (tickSecond 1 (firstTail a (tickFirst 1 F))) site site) ↔
      a = true := by
  dsimp only [outputField,Fork240.seed]
  rw [location]
  simp only [pairOpen,gainPair]
  rcases r with ⟨u,v⟩
  cases u <;> cases v <;> cases e <;> cases a <;> decide +kernel

theorem parallelGuard (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (e a : Bool) :
    runs parallelMake (backHome (closed m e a)) ↔ a = true := by
  obtain ⟨_,_,_,_,out⟩ := serves C hc hr m e
  change pairOpen true ((backHome (endRoom (atFirst (joined (ready (atGate m e))) a))).1.2
    site site) ↔ _
  rw [regroup,out]
  exact answerAt (reference m) e a

end Seeker.Choice273
