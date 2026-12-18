/-
APF Foundation Ledger — private research, Seeker 274
name: APFSeeker_one_continuation_after_either_service_meets_both_demands_at_exactly_six
title: The common continuation has both actual acquisitions and the full family under six keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Source241, Witness271, Contact272 and Choice273.
statement: The common continuation has both actual acquisitions and the full family under six keys. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_offer_runs_at_five_or_six_according_to_the_actual_earlier_key
import Theorems.Thm_APFSeeker_returning_after_the_lower_second_contact_opens_the_parallel_pair
import Definitions.Def_APFSeeker_OneCommonContinuationThatMeetsBothDemandsInSeries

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

theorem total (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b : Bool) :
    charge (complete m b) = pairKeys := by
  have t : charge parallelTest = {Sum.inl parallelKey} := by
    simp [parallelTest,parallelRead,parallelMake,Word.single,charge,keptByFragments,
      keptFrag,TiedGrid.kf,inlE,parallelKey]
  have u := allKeys C hc hr m b false false
  rw [whole,charge_append] at u
  rw [complete,serial,charge_append,charge_append,← Finset.union_assoc,u,charge_append,
    (Choice273.freeReturn Fork240.here).2,Finset.empty_union,t]
  change unionKeys b false ∪ {Sum.inl (bit true)} = pairKeys
  cases b <;> ext k <;>
    simp only [pairKeys,unionKeys,paid,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton] <;>
    tauto

theorem together (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (b : Bool) :
    let x := served m b
    Executes step serial x (reunited x) ∧
    history C hr (src m) (complete m b) (reunited x) pairKeys 6 := by
  intro x
  have pre := (prefixRun C hc hr m b).1
  have mid := (completed C hc hr m b false).2
  have can := canFinish x (reference m) (serve C hc hr m b).2.2.2.2
  have go := (Choice273.newEntry _ can).1
  have run : Executes step serial x (reunited x) :=
    (executes_append step _ _ _ _).mpr
      ⟨_,(Start256.splitAfter pre (request false false) _).mp mid.1,
        (executes_append step _ _ _ _).mpr ⟨_,(Choice273.freeReturn _).1,go⟩⟩
  have en : Executes step (complete m b) (src m) (reunited x) :=
    (executes_append step _ _ _ _).mpr ⟨_,pre,run⟩
  have p := total C hc hr m b
  exact ⟨run,en,Choice273.keptAfter C hr _ mid.2.1,p,
    Relative225.price C _ _ _ en _ p 6 (price false true)⟩

end Seeker.Request274
