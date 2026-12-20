/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_the_original_keeper_repeats_after_the_local_parallel_contact
title: The original keeper serves the entire family after the make and its closing read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: The original keeper serves the entire family after the make and its closing read. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheParallelContactAndOriginalKeeperAtTheReceivingCut
import Theorems.Thm_APFSeeker_the_parallel_read_separates_profiles_but_the_remake_can_join_them
import Theorems.Thm_APFSeeker_the_early_reads_test_the_old_entry_and_do_nothing_else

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

theorem keeper (C : NNReal) (hc : 1 ≤ C) (x : Room)
    (ok : satisfies C (respects C hc) x) :
    Executes step (pKeepTwo site).val.2 x (ServingMotion.finish x) ∧
    satisfies C (respects C hc) (ServingMotion.finish x) := by
  have h := (onTask C hc x).mp ok
  refine ⟨(ServingMotion.executes_iff _ _ _).mpr ⟨h (dGridTwo site)
    (Finset.mem_insert_self ..),rfl⟩,(onTask C hc _).mpr ?_⟩
  intro d hd
  have a := h d hd
  rw [heldTwo,Finset.mem_insert] at hd
  rcases hd with e | b
  · subst d
    exact a
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp b
    exact ServingMotion.finish_side x i

theorem localRun (C : NNReal) (hc : 1 ≤ C) (x : Room) (r : Bool)
    (op : runs parallelMake x)
    (ok : satisfies C (respects C hc) (act parallelMake x)) :
    (Executes step (contact r) x (ServingMotion.finish (act parallelMake x)) ↔
      r = false ∨ x.1.1 parallelKey = true) ∧
    satisfies C (respects C hc) (ServingMotion.finish (act parallelMake x)) := by
  obtain ⟨e,t⟩ := keeper C hc _ ok
  have a : Executes step pairTail x (ServingMotion.finish (act parallelMake x)) :=
    (executes_append step parallelTest (pKeepTwo site).val.2 _ _).mpr
      ⟨_,(Choice273.newEntry x op).1,e⟩
  refine ⟨?_,t⟩
  cases r
  · exact iff_of_true a (Or.inl rfl)
  · change Executes step (.cons parallelRead pairTail) _ _ ↔ _
    rw [oneStep]
    exact (and_iff_left a).trans (or_iff_right (by decide : true ≠ false)).symm

end Seeker.Before276
