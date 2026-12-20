/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_a_dark_second_contact_stays_dark_under_each_first_way_tick
title: A zero lower reading on the second way stays zero under every tick on the first
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: A zero lower reading on the second way stays zero under every tick on the first. Supplied world and the original typed continuation domain.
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

theorem stays (k : Fin 3) (F : JField) (h : dark F) : dark (tickFirst k F) := by
  intro p
  have a := h (MarkGrid.behind k p)
  have b := h (MarkGrid.ahead k p)
  simp only [tickFirst,low,swapJ,tickField,MarkWorld.relay,zeroJ,Num4.ext_iff] at a b ⊢
  omega

theorem initial (r : D) : dark (selected (packet r)) := by
  intro p
  by_cases h : p = pos false
  · simp only [selected,stamp,h,if_true]
    rcases r with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  · simp [selected,stamp,h,low,swapJ,zeroJ]

theorem allFive (r : D) : dark (afterOne (packet r)) :=
  stays 0 _ (stays 2 _ (stays 1 _ (stays 0 _ (stays 2 _ (initial r)))))

theorem noLower (x : Room) (zero : dark x.1.2) :
    ¬ runs secondLow (act (tick .first) x) := by
  rintro ⟨p,h⟩
  change TwoWays.secondOpen false (tickSecond 1 x.1.2 p (pos false)) at h
  have off := zero p
  simp [TwoWays.secondOpen,MarkWorld.SideOpen,tickField,tickSecond,MarkWorld.relay,
    low,swapJ,zeroJ,Num4.ext_iff,MarkGrid.ahead,pos,site] at h off
  omega

end Seeker.Prepare275
