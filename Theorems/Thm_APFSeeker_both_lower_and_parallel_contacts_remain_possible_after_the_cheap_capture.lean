/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_both_lower_and_parallel_contacts_remain_possible_after_the_cheap_capture
title: The new field still admits both responses in the absence of a preliminary read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: The new field still admits both responses in the absence of a preliminary read. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoEarlierOffersAtTheReachedFirstFilter

set_option autoImplicit false

namespace Seeker.Prepare275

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

open Seeker.Choice273 (firstTail secondTail)
open TwoWaysGrid (pairOpen)

theorem direction (r : RingTest.D) :
    let j := Fork240.mix (field r)
    TwoWays.firstOpen false (j (pos false) (pos true)) ∧
    TwoWays.secondOpen false (j (pos true) (pos false)) ∧
    ¬ TwoWays.secondOpen false (TwoWays.gainFirst false (j (pos false) (pos false))) := by
  dsimp only [field,outputField]
  rw [(Fork240.mixedLaw _ _ _ _).2.2.1,(Fork240.mixedLaw _ _ _ _).2.1,
    (Fork240.mixedLaw _ _ _ _).2.2.2]
  simp only [TwoWays.firstOpen,TwoWays.secondOpen,TwoWays.gainFirst,MarkWorld.SideOpen]
  rcases r with ⟨u,v⟩
  cases u <;> cases v <;> decide +kernel

theorem answerHome (r : RingTest.D) (a : Bool) :
    pairOpen true (secondTail (tickSecond 1 (firstTail a (tickFirst 1 (field r)))) site site) ↔
      a = true := by
  dsimp only [field,outputField,Fork240.seed]
  rw [Choice273.location]
  simp only [pairOpen,gainPair]
  rcases r with ⟨u,v⟩
  cases u <;> cases v <;> cases a <;> decide +kernel

theorem needed (x : Room) (r : RingTest.D) (out : x.1.2 = field r) (a : Bool) :
    let s := joined x
    runs (takeSide true false) s ∧
    (runs (takeSide false false) (atFirst s a) ↔ a = false) ∧
    (runs parallelMake (backHome (endRoom (atFirst s a))) ↔ a = true) := by
  intro s
  have fld : s.1.2 = Fork240.mix (field r) := congrArg Fork240.mix out
  obtain ⟨p,q,b⟩ := direction r
  refine ⟨⟨pos true,?_⟩,?_,?_⟩
  · change TwoWays.firstOpen false (s.1.2 (pos false) (pos true))
    rw [fld]
    exact p
  · cases a
    · refine iff_of_true ⟨pos true,?_⟩ rfl
      change TwoWays.secondOpen false (s.1.2 (pos true) (pos false))
      rw [fld]
      exact q
    · change runs (takeSide false false) (first s false) ↔ _
      rw [Fork240.secondOpen,fld]
      exact iff_of_false b (by decide)
  · change pairOpen true ((backHome (endRoom (atFirst (joined x) a))).1.2 site site) ↔ _
    rw [Choice273.regroup,out]
    exact answerHome r a


theorem actHere (C : NNReal) (hr : Respects C) (x : Room) (r : RingTest.D)
    (out : x.1.2 = field r) (onKey : x.1.1 slot = true) (t : satisfies C hr x) (i : Bool) :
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

end Seeker.Prepare275
