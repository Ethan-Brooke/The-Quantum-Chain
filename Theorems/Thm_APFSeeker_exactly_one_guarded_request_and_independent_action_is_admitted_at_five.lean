/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_exactly_one_guarded_request_and_independent_action_is_admitted_at_five
title: One positive request and first action pair is admitted even with unbounded spare capacity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: One positive request and first action pair is admitted even with unbounded spare capacity. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_trial_and_the_two_conditional_admissions_with_their_whole_costs
import Theorems.Thm_APFSeeker_no_wrong_first_action_can_complete_either_reached_request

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

theorem action (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b g i a : Bool)
    (h : InClass C gTwo (src m) ⟨gTwo,experiment m b g i a⟩) : a = i := by
  obtain ⟨z,e⟩ := h.1
  have en := (Start256.splitAfter (prefixRun C hc hr m b).1
    ((if g then approach i else hops).append (alternative i a)) z).mp e
  apply necessary C hc hr m b i a z
  cases g
  · obtain ⟨v,u,t⟩ := (executes_append step hops (alternative i a) _ _).mp en
    have eq : v = joined (served m b) :=
      (Pair083.reached83 _ u).symm.trans (Pair083.reached83 _ (freeHops _).2.2.2.2.1)
    exact eq ▸ t
  · exact ((readBefore C hc hr m b i _ _).mp en).2

theorem withoutRead (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b i a : Bool) :
    InClass C gTwo (src m) ⟨gTwo,experiment m b false i a⟩ ↔
      a = i ∧ (if i = b then (5 : NNReal) else 6) ≤ cap C gTwo := by
  constructor
  · intro h
    have e := action C hc hr m b false i a h
    subst a
    rw [agree] at h
    exact ⟨rfl,(bareIff C hc hr m b i).mp h⟩
  · rintro ⟨rfl,h⟩
    rw [agree,bareIff C hc hr]
    exact h

theorem withRead (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b i a : Bool) :
    InClass C gTwo (src m) ⟨gTwo,experiment m b true i a⟩ ↔
      a = i ∧ i = b ∧ 5 ≤ cap C gTwo := by
  constructor
  · intro h
    have e := action C hc hr m b true i a h
    subst a
    rw [agree] at h
    exact ⟨rfl,(guardIff C hc hr m b i).mp h⟩
  · rintro ⟨rfl,h⟩
    rw [agree,guardIff C hc hr]
    exact h

theorem unique (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b : Bool)
    (room : 5 ≤ cap C gTwo) :
    ∃! ia : Bool × Bool, InClass C gTwo (src m) ⟨gTwo,experiment m b true ia.1 ia.2⟩ := by
  refine ⟨(b,b),(withRead C hc hr m b b b).mpr ⟨rfl,rfl,room⟩,?_⟩
  rintro ⟨i,a⟩ h
  obtain ⟨rfl,rfl,_⟩ := (withRead C hc hr m b i a).mp h
  rfl

end Seeker.Request274
