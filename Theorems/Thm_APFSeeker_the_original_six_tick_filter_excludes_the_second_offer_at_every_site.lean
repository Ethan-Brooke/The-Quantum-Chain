/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_the_original_six_tick_filter_excludes_the_second_offer_at_every_site
title: The second offer fails at its first make on the projected branch only
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: The second offer fails at its first make on the projected branch only. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_dark_second_contact_stays_dark_under_each_first_way_tick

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

theorem reached (m : Memory) : (stem m).1.2 = afterOne (packet (reference m)) := by
  change (crossed (start m true true)).1.2 = _
  rw [Witness271.crossingField,Witness271.filterSlice _ _ (Witness271.located m true)]
  rfl

theorem blocked (m : Memory) : ¬ runs secondLow (act (tick .first) (stem m)) :=
  noLower _ (by rw [reached]; exact allFive _)

theorem atOtherGate (m : Memory) :
    runs secondLow (act (tick .first) (atGate m false)) := by
  apply Request274.secondOpen
  rw [(Witness271.physical m false).2.2.2.2.1,onlyAtJ,if_pos ⟨rfl,rfl⟩]
  generalize reference m = r
  rcases r with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem secondTest (m : Memory) (e : Bool) :
    runs secondLow (act (tick .first) (atGate m e)) ↔ e = false := by
  cases e
  · exact iff_of_true (atOtherGate m) rfl
  · exact iff_of_false (blocked m) (by decide)

theorem denied (m : Memory) (z : Room) : ¬ Executes step (seedWord false) (stem m) z := by
  intro en
  obtain ⟨_,firstSix,_⟩ := (executes_append step secondCarry (.single (pickup false)) _ _).mp en
  obtain ⟨_,⟨_,rfl⟩,_,⟨no,_⟩,_⟩ := firstSix
  exact blocked m no

end Seeker.Prepare275
