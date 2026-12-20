/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_the_original_receiver_reaches_the_parallel_make_with_either_old_bit
title: The exact incoming room allows the make with either bit and the optional test uses its old value
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: The exact incoming room allows the make with either bit and the optional test uses its old value. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheParallelContactAndOriginalKeeperAtTheReceivingCut
import Theorems.Thm_APFSeeker_the_unaltered_receiver_can_remake_and_close_without_the_initial_read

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

theorem pathPrice : charge travel = {Sum.inl slot} := by
  have e : charge (front true) = {Sum.inl slot} := by
    simp [front,singleTest,takeSide,check,slot,Word.single,TiedGrid.wayRec,TwoWaysGrid.recAt,TwoWays.axisOf,
      charge,keptByFragments,keptFrag,TiedGrid.kf,inlE]
  rw [travel,charge_append,charge_append,charge_append,e,
    (Choice273.freeReturn Fork240.here).2,(freeHops Fork240.here).2.2.2.2.2,
    (finish (joined Fork240.here)).2,Finset.union_empty,Finset.union_empty,Finset.empty_union]

theorem arrived (C : NNReal) (hc : 1 ≤ C) (m : Memory) (q : Bool) :
    Executes step (arrival m q) (src m) (incoming m q) ∧
    (incoming m q).1.1 parallelKey = q ∧ runs parallelMake (incoming m q) ∧
    act parallelMake (incoming m q) = final m true true := by
  let x := finishAt m q
  have val := (Prepare275.serve C hc (respects C hc) m q).2.2.2.2
  obtain ⟨go,_,op⟩ := Prepare275.needed x (reference m) val true
  have onKey := (Prepare275.lights C hc m q true).1
  have fst := (firstDone (joined x) true onKey go).1
  have fly : Executes step travel x (incoming m q) :=
    (executes_append step _ _ _ _).mpr ⟨_,(freeHops x).2.2.2.2.1,
      (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
        ⟨_,fst,(finish _).1⟩,(Choice273.freeReturn _).1⟩⟩
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,(historyAt C hc m q).1,fly⟩,?_,
    op.mpr rfl,?_⟩
  · apply Bool.eq_iff_iff.mpr
    rw [First224.bookLaw _ fly,pathPrice]
    change ((finishAt m q).1.1 (bit true) = true ∨ _) ↔ _
    rw [(Prepare275.lights C hc m q true).2]
    have ne : address ∉ ({Sum.inl slot} : Finset (Rec gTwo)) := by decide
    exact (or_iff_left ne).trans (and_iff_left rfl)
  · change final m q true = _
    cases q
    · exact (identical C hc m).symm
    · rfl

end Seeker.Before276
