/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_returning_after_the_lower_second_contact_opens_the_parallel_pair
title: A return after making the lower second entry opens a fresh parallel test of the field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: A return after making the lower second entry opens a fresh parallel test of the field. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_returned_field_opens_the_lower_and_parallel_tests_in_opposite_ways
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

open Choice273 (firstTail secondTail)
open TwoWaysGrid (madeSecondF pairOpen)

theorem flipTick1 (k : Fin 3) (F : JField) :
    flip (tickFirst k F) = tickSecond k (flip F) := rfl

theorem flipTick2 (k : Fin 3) (F : JField) :
    flip (tickSecond k F) = tickFirst k (flip F) := rfl

theorem roll (s : Room) :
    flip (backHome (target s false)).1.2 =
      secondTail (tickSecond 1 (firstTail true (tickFirst 1 (flip s.1.2)))) := by
  change flip (tickSecond 0 (tickSecond 2 (tickSecond 1
    (Home263.lapOne (tickSecond 0 (tickSecond 2 (tickFirst 0 (tickFirst 2
      (madeSecondF (pos false) false (Fork240.mix s.1.2)))))))))) = _
  simp only [Fork240.mix,Fork240.split,Home263.lapOne,secondTail,firstTail,if_true,
    flipTick2,flipTick1,flipFilter,Choice273.cross,Choice273.exchange]

theorem swapped (r : RingTest.D) :
    pairOpen true (secondTail (tickSecond 1
      (firstTail true (tickFirst 1 (flip (returned r))))) site site) := by
  dsimp only [returned,outputField,Fork240.seed]
  rw [flipPoint,Choice273.location]
  simp only [pairOpen,gainPair]
  rcases r with ⟨u,v⟩
  cases u <;> cases v <;> decide +kernel

theorem canFinish (s : Room) (r : RingTest.D) (out : s.1.2 = returned r) :
    runs parallelMake (backHome (target s false)) := by
  have h := swapped r
  rw [← out,← roll] at h
  change pairOpen true ((backHome (target s false)).1.2 site site)
  intro closed
  apply h
  exact congrArg swapJ closed

end Seeker.Request274
