/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_no_wrong_first_action_can_complete_either_reached_request
title: The same reached receiver rules out each wrong first action independently of cost
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: The same reached receiver rules out each wrong first action independently of cost. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_offer_runs_at_five_or_six_according_to_the_actual_earlier_key
import Definitions.Def_APFSeeker_AnIndependentChoiceOfRequestAndFirstAction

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

theorem agree (m : Memory) (b g i : Bool) :
    experiment m b g i i = whole m b g i := by cases i <;> rfl

theorem necessary (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (b i a : Bool) (z : Room)
    (en : Executes step (alternative i a) (joined (served m b)) z) : a = i := by
  let s := joined (served m b)
  obtain ⟨go,l,p⟩ := needed (served m b) (reference m) (serve C hc hr m b).2.2.2.2 a
  obtain ⟨fr,lit,_⟩ := firstDone s a (recorded C hc hr m b i).1 go
  cases i
  · change Executes step ((checkTwo a).append close) s z at en
    obtain ⟨v,tested,_⟩ := (executes_append step _ _ _ _).mp en
    obtain ⟨u,firstAct,secondAct⟩ := (executes_append step (front a) (readBoth false false) _ _).mp tested
    have same : u = atFirst s a :=
      (Pair083.reached83 _ firstAct).symm.trans (Pair083.reached83 _ fr)
    subst u
    exact l.mp ((Contact272.lastDone _ lit _).mp secondAct).1
  · have stop : Executes step ((front a).append close) s (endRoom (atFirst s a)) :=
      (executes_append step _ _ _ _).mpr ⟨_,fr,(finish _).1⟩
    obtain ⟨v,flight,tail⟩ := (executes_append step ((front a).append close)
      (returnFlight.append parallelTest) s z).mp en
    have same : v = endRoom (atFirst s a) :=
      (Pair083.reached83 _ flight).symm.trans (Pair083.reached83 _ stop)
    subst v
    exact p.mp (Choice273.needsMake _ _ tail)

end Seeker.Request274
