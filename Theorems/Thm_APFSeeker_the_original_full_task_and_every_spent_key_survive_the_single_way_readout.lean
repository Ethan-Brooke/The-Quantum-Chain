/-
APF Foundation Ledger — private research, Seeker 272
name: APFSeeker_the_original_full_task_and_every_spent_key_survive_the_single_way_readout
title: The original full task survives both positive routes and every future counts the whole bill
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Before117, Source241, Remainder269 and Witness271.
statement: The original full task survives both positive routes and every future counts the whole bill. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_second_way_make_passes_both_rereads_but_only_one_remake
import Theorems.Thm_APFSeeker_a_single_fresh_second_way_record_completes_the_two_address_comparison_at_five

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

theorem live (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (e again : Bool)
    (go : again = false ∨ e = false) :
    let s := joined (ready (atGate m e))
    let z := reached m e again
    s.1.1 (entry false false) = false ∧
    z.1.1 (entry false false) = true ∧ z.1.1 slot = true ∧
    history C hr (src m) (completed m e again) z (Fork240.five false false) 5 := by
  intro s z
  have a := bothOrders C hc hr m e
  obtain ⟨lit,off,yes,_⟩ := contacts C hc hr m e
  obtain ⟨_,kept,bk,_⟩ := firstDone s again lit yes
  have run : Executes step (checkTwo again) s (atSecond s again) :=
    (compare C hc hr m e again _).mpr ⟨go,rfl⟩
  have en : Executes step (completed m e again) (src m) z := by
    refine (executes_append step _ _ _ _).mpr ⟨_,a.1,?_⟩
    exact (executes_append step _ _ _ _).mpr
      ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(freeHops _).2.2.2.2.1,run⟩,(finish _).1⟩
  have save : z.1.1 slot = true := by
    change Function.update (atFirst s again).1.1 (entry false false) true
      (entry true false) = true
    rw [Function.update_of_ne (by intro h; cases h),kept]
  have task : satisfies C hr z := by
    apply keptTask C hr _ _ a.2.1
    · exact (notPair (atFirst s again) false false).trans
        (congrFun bk (TiedGrid.pairRec (0,0) site false))
    · cases again <;> rfl
  have paid := allFive C hc hr m e again
  exact ⟨off,keeps (atFirst s again) false false,save,en,task,paid,
    Relative225.price C _ _ _ en _ paid 5 (Fork240.counts false false).2⟩

theorem executed (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (e again : Bool) :
    (∃ z, Executes step (completed m e again) (src m) z) ↔
    again = false ∨ e = false := by
  refine ⟨?_,fun h => ⟨_,(live C hc hr m e again h).2.2.2.1⟩⟩
  rintro ⟨z,h⟩
  have a := (Start256.splitAfter (bothOrders C hc hr m e).1 _ _).mp h
  obtain ⟨t,r,_⟩ := (executes_append step _ close _ _).mp a
  obtain ⟨u,p,q⟩ := (executes_append step hops (checkTwo again) _ _).mp r
  have eq : u = joined (ready (atGate m e)) :=
    (Pair083.reached83 _ p).symm.trans (Pair083.reached83 _ (freeHops _).2.2.2.2.1)
  subst u
  exact ((compare C hc hr m e again t).mp q).1

theorem admitted (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (e again : Bool) :
    InClass C gTwo (src m) ⟨gTwo,completed m e again⟩ ↔
    (again = false ∨ e = false) ∧ 5 ≤ cap C gTwo := by
  change ((∃ z, Executes step (completed m e again) (src m) z) ∧
    calibration gTwo (charge (completed m e again)) ≤ _) ↔ _
  rw [executed C hc hr,allFive C hc hr,(Fork240.counts false false).2]

end Seeker.Contact272
