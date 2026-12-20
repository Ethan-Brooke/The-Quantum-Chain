/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_both_destinations_of_the_first_filter_arrive_at_the_same_service_field
title: Both captures leave the identical whole incoming field and the same marks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: Both captures leave the identical whole incoming field and the same marks. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_first_six_tick_offer_executes_and_the_second_one_cannot_begin_its_make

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

theorem wire (x : Room) (q : Bool) : (crossed (grab q x)).2 = x.2 := rfl

theorem transfer (x : Room) (j k : Joint2)
    (loc : x.1.2 = onlyAtJ site site j) (eq : low j = low k) (nz : low j ≠ zeroJ.1) :
    Executes step carry x (crossed x) ∧ (crossed x).1.2 = afterOne k ∧
    (crossed x).1.2 site = onlyAtJ site site (back k) site := by
  have en := Request274.filterRun x (by rw [loc,onlyAtJ,if_pos ⟨rfl,rfl⟩]; exact nz)
  have sel : selected j = selected k := by unfold selected; rw [eq]
  have out : (crossed x).1.2 = afterOne k := by
    rw [Witness271.crossingField,loc,Witness271.filterSlice _ _ rfl,sel]
    rfl
  exact ⟨en,out,(congrFun out site).trans (Witness271.homeReturn k)⟩

theorem merge (m : Memory) (q : Bool) :
    Executes step (prepare m q) (src m) (next m q) ∧
    (next m q).1.2 = afterOne (given (reference m)) ∧
    (next m q).2 = (stem m).2 ∧
    (next m q).1.2 site = onlyAtJ site site (value (reference m)) site := by
  obtain ⟨_,_,eq,nz,_⟩ := number (reference m) q
  obtain ⟨en,grid,slice⟩ := transfer _ _ _ (point m q) eq nz
  have before : Executes step ((Witness271.launch m true).append (firstPick q))
      (src m) (grab q (stem m)) := (executes_append step _ _ _ _).mpr
    ⟨stem m,(Witness271.physical m true).2.2.2.2.2,go m q⟩
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,before,en⟩,grid,wire _ _,slice⟩

end Seeker.Prepare275
