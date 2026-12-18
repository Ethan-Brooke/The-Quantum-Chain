/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_the_full_task_still_holds_after_the_chosen_lower_or_parallel_response
title: The two complete physical responses preserve every carried task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: The two complete physical responses preserve every carried task. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_returned_field_opens_the_lower_and_parallel_tests_in_opposite_ways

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

theorem actHere (C : NNReal) (hr : Respects C) (x : Room) (r : RingTest.D)
    (out : x.1.2 = returned r) (onKey : x.1.1 slot = true) (t : satisfies C hr x) (i : Bool) :
    Executes step (response i) (joined x) (target x i) ∧ satisfies C hr (target x i) := by
  let s := joined x
  obtain ⟨go,l,p⟩ := needed x r out i
  obtain ⟨en,h,bk,_⟩ := firstDone s i onKey go
  cases i
  · have done : Executes step (checkTwo false) s (atSecond s false) :=
      (executes_append step _ _ _ _).mpr ⟨_,en,
        (Contact272.lastDone _ h _).mpr ⟨l.mpr rfl,rfl⟩⟩
    refine ⟨(executes_append step (checkTwo false) close _ _).mpr
      ⟨_,done,(finish _).1⟩,?_⟩
    apply keptTask C hr _ _ t
    · exact (notPair (atFirst s false) false false).trans
        (congrFun bk (TiedGrid.pairRec (0,0) site false))
    · rfl
  · have stop : Executes step ((front true).append close) s (endRoom (atFirst s true)) :=
      (executes_append step _ _ _ _).mpr ⟨_,en,(finish _).1⟩
    have ok : satisfies C hr (endRoom (atFirst s true)) :=
      keptTask C hr _ _ t (congrFun bk (TiedGrid.pairRec (0,0) site false)) rfl
    have live := Choice273.newEntry _ (p.mpr rfl)
    refine ⟨?_,Choice273.keptAfter C hr _ ok⟩
    change Executes step (((front true).append close).append
      (returnFlight.append parallelTest)) _ _
    exact (executes_append step _ _ _ _).mpr ⟨_,stop,
      (executes_append step _ _ _ _).mpr ⟨_,(Choice273.freeReturn _).1,live.1⟩⟩

end Seeker.Request274
