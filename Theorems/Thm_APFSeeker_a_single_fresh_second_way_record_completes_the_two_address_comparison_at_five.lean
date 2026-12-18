/-
APF Foundation Ledger — private research, Seeker 272
name: APFSeeker_a_single_fresh_second_way_record_completes_the_two_address_comparison_at_five
title: The two single way comparisons use exactly the same five addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Before117, Source241, Remainder269 and Witness271.
statement: The two single way comparisons use exactly the same five addresses. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheOldFirstAddressAndOneNewSecondWayAddressAfterService

set_option autoImplicit false

namespace Seeker.Contact272

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open Seeker.Before117 (mirror spin reflectAt reflectTick)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Witness271 (back inlet serves bothOrders)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)

theorem sameCharge (again : Bool) :
    charge (checkTwo again) = {Fork240.key false false,Fork240.key true false} := by
  cases again
  · simp [checkTwo,front,readBoth,takeSide,check,Word.single,charge,keptByFragments,
      keptFrag,TiedGrid.kf,inlE,Fork240.key,entry,Word.append]
  · exact Fork240.chargeBoth false false

theorem allFive (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (e again : Bool) : charge (completed m e again) = Fork240.five false false := by
  rw [completed,charge_append,(bothOrders C hc hr m e).2.2.1,sequence,charge_append,
    (finish Fork240.here).2,Finset.union_empty,charge_append,(freeHops (ready (atGate m e))).2.2.2.2.2,
    Finset.empty_union,sameCharge]
  change Fork240.four false ∪ {Fork240.key false false,Fork240.key true false} = _
  ext r
  simp only [Fork240.five,Fork240.four,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton]
  tauto

end Seeker.Contact272
