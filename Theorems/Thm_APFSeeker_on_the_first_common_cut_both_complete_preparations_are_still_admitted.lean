/-
APF Foundation Ledger — private research, Seeker 275
name: APFSeeker_on_the_first_common_cut_both_complete_preparations_are_still_admitted
title: At the unfiltered common cut neither original preparation is selected by admission
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272, Choice273 and Request274.
statement: At the unfiltered common cut neither original preparation is selected by admission. Supplied world and the original typed continuation domain.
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

theorem respects (C : NNReal) (hc : 1 ≤ C) : Respects C :=
  APFOne.each_distinction_of_the_one_world_is_fixed_by_what_can_follow C hc

theorem tie (C : NNReal) (hc : 1 ≤ C) (m : Memory) (b : Bool) :
    history C (respects C hc) (src m) (Request274.whole m b true b)
      (target (Request274.served m b) b) (paid b) 5 ∧
    (InClass C gTwo (src m) ⟨gTwo,Request274.whole m b true b⟩ ↔ 5 ≤ cap C gTwo) := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := Request274.named C hc (respects C hc) m b
  exact ⟨h,h.2.2.2.2.1⟩

theorem noUnique (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    ¬ ∃! b, InClass C gTwo (src m) ⟨gTwo,Request274.whole m b true b⟩ := by
  rintro ⟨b,h,one⟩
  have room := (tie C hc m b).2.mp h
  have l := one false ((tie C hc m false).2.mpr room)
  have r := one true ((tie C hc m true).2.mpr room)
  exact Bool.false_ne_true (l.trans r.symm)

theorem bypass (C : NNReal) (hc : 1 ≤ C) (m : Memory) :
    history C (respects C hc) (src m) (Witness271.service m true)
      (ready (stem m)) four 4 := by
  obtain ⟨_,_,_,_,_,_,h⟩ := Witness271.fourService C hc (respects C hc) m true
  exact h

end Seeker.Prepare275
