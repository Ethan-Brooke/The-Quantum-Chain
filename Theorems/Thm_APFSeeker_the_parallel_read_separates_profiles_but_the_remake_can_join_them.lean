/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_the_parallel_read_separates_profiles_but_the_remake_can_join_them
title: The parallel answer distinguishes two actual profiles outside the entire original family
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: The parallel answer distinguishes two actual profiles outside the entire original family. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_unaltered_receiver_can_remake_and_close_without_the_initial_read
import Definitions.Def_APFSeeker_TheParallelSideOfTheOriginalReceiver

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

theorem onTask (C : NNReal) (hc : 1 ≤ C) (x : Room) :
    satisfies C (respects C hc) x ↔ ∀ d ∈ heldTwo site, d.val x = true := by
  constructor
  · intro h d hd
    exact h _ (Finset.mem_map.mpr ⟨d,hd,rfl⟩)
  · intro h t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
    exact h d hd

theorem profiles (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    parallelSide ∉ heldTwo site ∧
    cls C (finishAt m true) ≠ cls C (finishAt m false) ∧
    cls C (final m true true) = cls C (final m false true) := by
  have d := gap C hc m
  have yes : parallelSide.val (finishAt m true) = true := d.2.2.1
  have no : parallelSide.val (finishAt m false) = false := d.2.2.2.1
  refine ⟨?_,?_,congrArg (cls C) (identical C hc m)⟩
  · intro h
    have ok := (onTask C hc _).mp (historyAt C hc m false).2.1 parallelSide h
    exact Bool.false_ne_true (no.symm.trans ok)
  · intro e
    let t := (APFB06.taskEquiv (InClass C gTwo) (Delta gTwo) (respects C hc gTwo)).symm
      parallelSide
    have same := congrArg t.val e
    change parallelSide.val (finishAt m true) = parallelSide.val (finishAt m false) at same
    exact Bool.false_ne_true (no.symm.trans (same.symm.trans yes))

end Seeker.Before276
