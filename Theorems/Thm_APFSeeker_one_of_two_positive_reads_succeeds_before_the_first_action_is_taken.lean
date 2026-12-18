/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_one_of_two_positive_reads_succeeds_before_the_first_action_is_taken
title: The existing positive guard selects one route before the reread or remake
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: The existing positive guard selects one route before the reread or remake. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_whole_service_histories_cost_five_and_keep_their_exact_earlier_keys
import Definitions.Def_APFSeeker_TheMatchedAndCrossedRequestsOnTheReturnedReceiver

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

theorem reading (x : Room) (i : Bool) (z : St both) :
    Executes step (approach i) x z ↔ x.1.1 (bit i) = true ∧ z = joined x := by
  have hop := (freeHops x).2.2.2.2.1
  cases i
  · change Executes step (hops.append (.single (check false false))) x z ↔ _
    rw [executes_append]
    constructor
    · rintro ⟨v,firstHop,lastRead⟩
      have same : v = joined x := (Pair083.reached83 _ firstHop).symm.trans (Pair083.reached83 _ hop)
      subst v
      obtain ⟨_,⟨k,rfl⟩,eq⟩ := lastRead
      cases eq
      exact ⟨k,rfl⟩
    · rintro ⟨k,rfl⟩
      exact ⟨_,hop,_,⟨k,rfl⟩,rfl⟩
  · change Executes step ((Word.single parallelRead).append hops) x z ↔ _
    rw [executes_append]
    constructor
    · rintro ⟨_,⟨_,⟨k,rfl⟩,eq⟩,run⟩
      cases eq
      exact ⟨k,(Pair083.reached83 _ run).symm.trans (Pair083.reached83 _ hop)⟩
    · rintro ⟨k,rfl⟩
      exact ⟨_,⟨_,⟨k,rfl⟩,rfl⟩,hop⟩

theorem readBefore (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (b i : Bool) {h : Ctx} (w : Word Fr both h) (z : St h) :
    Executes step ((approach i).append w) (served m b) z ↔
      i = b ∧ Executes step w (joined (served m b)) z := by
  rw [executes_append]
  simp only [reading,(recorded C hc hr m b i).2]
  constructor
  · rintro ⟨_,⟨e,rfl⟩,next⟩
    exact ⟨e,next⟩
  · exact fun ⟨e,t⟩ => ⟨_,⟨e,rfl⟩,t⟩

end Seeker.Request274
