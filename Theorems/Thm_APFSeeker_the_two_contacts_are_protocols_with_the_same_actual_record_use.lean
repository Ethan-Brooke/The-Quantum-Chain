/-
APF Foundation Ledger — private research, Seeker 276
name: APFSeeker_the_two_contacts_are_protocols_with_the_same_actual_record_use
title: Both local words are joined protocols with the same kept set
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Choice273, Request274 and Prepare275.
statement: Both local words are joined protocols with the same kept set. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheParallelContactAndOriginalKeeperAtTheReceivingCut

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

theorem gridProtocol (r : Bool) :
    gridPart r ∈ TiedGrid.protocols (0,0) := by
  intro k h
  have a : k = parallelKey ∨ k = TiedGrid.pairRec (0,0) site false := by
    cases r <;>
      simp [gridPart,gridTail,Word.single,keptByFragments,TiedGrid.keptFrag,TiedGrid.kf] at h <;>
      exact h
  rcases a with e | e
  · exact ⟨Sum.inr (site,true),e⟩
  · exact ⟨Sum.inr (site,false),e⟩

theorem protocol (r : Bool) : (⟨gTwo,contact r⟩ : WordFrom Fr gTwo) ∈ protocols gTwo := by
  refine ⟨gridPart r,gridProtocol r,
    (APFMark.Words.pOf APFMark.Inside.twoModulators
      (APFMark.Inside.marksAt APFMark.Inside.twoModulators Finset.univ)).val,
    Subtype.property _,?_⟩
  cases r <;> rfl

theorem spent (r : Bool) : charge (contact r) = localSet := by
  have p : charge parallelTest = {address} := by
    simp [parallelTest,parallelRead,parallelMake,address,parallelKey,Word.single,
      charge,keptByFragments,keptFrag,inlE,TiedGrid.kf]
  have h : charge pairTail = localSet := by
    have e := charge_append parallelTest (pKeepTwo site).val.2
    rw [p,Finset.singleton_union] at e
    exact e
  cases r
  · exact h
  · change keptFrag gTwo gTwo gTwo parallelRead ∪ charge pairTail = _
    rw [h]
    have e : keptFrag gTwo gTwo gTwo parallelRead = {address} := by
      simp [parallelRead,keptFrag,TiedGrid.kf,inlE,address,parallelKey]
    rw [e,Finset.singleton_union,localSet,Finset.insert_idem]

end Seeker.Before276
