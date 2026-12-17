/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_the_new_record_is_read_back_and_the_full_carried_task_survives
title: The additional acquisition survives two further ticks and preserves the original task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: The additional acquisition survives two further ticks and preserves the original task. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_next_opposed_guard_fails_despite_full_service_on_both_original_launches
import Definitions.Def_APFSeeker_OneFurtherStepAndAReceiverAwayFromHome

set_option autoImplicit false

namespace Seeker.Next218
open Seeker.Link217
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
open Seeker.Mark216
open APFOne.Quarter (LinksQ StQ actQO runsQO stepQO InClassQO)
open APFOne.TurnWriter (writer writeServe)
open APFPaper6.TwoWaysGrid (onlyAtJ gainPair)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFSib.Links (tickSecondThrough tickThrough trueFrom iPow iTurn)
open Seeker.Coupling (put cutQ twiceQ passage trial motion)
open Seeker.Derivation (flat flatFinish flatWrite sameWord)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
noncomputable section

open APFOne.TurnWriter (pairKey)

theorem fresh : entering.1.1.1 tag = false ∧ fourthKey ∉ keys := by
  constructor
  · change decide (tag = pairKey site) = false
    decide
  change fourthKey ∉ resource gTwo (pKeepTwo site).val
  rw [ServingMotion.original_records]
  simp [fourthKey,tag,TiedGrid.wayRec,TiedGrid.pairRec,inlE,inrE]

theorem price :
    charge witness = {fourthKey} ∧ charge watched = insert fourthKey keys ∧
    calibration gTwo (charge watched) = 4 ∧
    ∀ ε : NNReal, Price086.bill86 ε watched = 4*ε := by
  have a : charge witness = {fourthKey} := by
    simp [witness,depart,mark,listen,onZ,onX,charge,keptByFragments,keptFrag,TiedGrid.kf,
      inlE,tag,fourthKey]
  have b : charge watched = insert fourthKey keys := by
    rw [watched,charge_append,a,totalWord,charge_append,Coupling.cost.1,
      Finset.union_empty,Coupling.cost.2.1,Finset.union_comm,Finset.singleton_union]
  have size : keys.card = 3 := by
    have t := ServingMotion.exact_bill site
    change (keys.card : NNReal) = 3 at t
    exact_mod_cast t
  have v : calibration gTwo (charge watched) = 4 := by
    change ((charge watched).card : NNReal) = 4
    rw [b,Finset.card_insert_of_notMem fresh.2,size]
    norm_num
  exact ⟨a,b,v,fun ε => by unfold Price086.bill86; rw [v,mul_comm]⟩

theorem posts : runsQO listen posted ∧ lastRoom.1.1.1 tag = true := by
  have e : Function.update entering.1.1.1 tag true tag = true := Function.update_self ..
  exact ⟨e,e⟩

theorem remains (C : NNReal) (hr : Respects C) (h : satisfies C hr (dest false)) :
    satisfies C hr lastBase := by
  intro t ht
  have ok := h t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val (dest false) = true at ok
  change d.val lastBase = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d
    change (dest false).1.1 (pairKey site) = true at ok
    change Function.update (dest false).1.1 tag true (pairKey site) = true
    rw [Function.update_of_ne (by decide : pairKey site ≠ tag)]
    exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    change Fin 2 at i
    fin_cases i <;> exact ok

end

end Seeker.Next218
