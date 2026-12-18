/-
APF Foundation Ledger — private research, Seeker 270
name: APFSeeker_the_two_omissions_reconstruct_the_whole_missing_field_at_the_scheduled_make
title: Both omissions account for the entire missing field on two equal cost schedules
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, original APFOne, Raw267, Balance268, Seeker 269 and Sib 594.
statement: Both omissions account for the entire missing field on two equal cost schedules. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_moving_one_home_make_to_the_finish_preserves_both_totals_and_the_entire_room

set_option autoImplicit false

namespace Seeker.Persistence270

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

open Seeker.Remainder269 (kept rest splitField restore)
open Seeker.Home263 (route)
open Seeker.Write259 (make)

theorem cancelField (A B D : JField) (h : addField A B = addField A D) : B = D := by
  funext p q
  have t := congrFun (congrFun h p) q
  simp only [addField,jadd,nadd,Prod.mk.injEq,Num4.mk.injEq,add_right_inj] at t
  exact Prod.ext (Num4.ext t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2)
    (Num4.ext t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)

theorem commonTime (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let F := (start m true false).1.2
    let D := fly (fly (rest F))
    let u := incoming m true false
    let v := incoming m true true
    let a := (route m true false).append make
    let b := route m true true
    let f := ready (start m true false)
    addField v.1.2 D = u.1.2 ∧ addField (rest v.1.2) D = rest u.1.2 ∧
    D ≠ (fun _ _ => zeroJ) ∧ cls C u ≠ cls C v ∧
    changeCount gTwo a = changeCount gTwo b ∧ charge a = charge b ∧
    history C hr (src m) a f keys 3 ∧ history C hr (src m) b f keys 3 ∧
    InClass C gTwo (src m) ⟨gTwo,a⟩ ∧ InClass C gTwo (src m) ⟨gTwo,b⟩ := by
  intro F D u v a b f
  obtain ⟨_,_,_,_,hu,hv,diff,_⟩ := Remainder269.merge C hc hr m
  let w := written (start m true false)
  have travel : addField v.1.2 D = u.1.2 := by
    change addField (fly (fly (kept F))) (fly (fly (rest F))) = fly (fly F)
    have law (G H : JField) : fly (fly (addField G H)) =
        addField (fly (fly G)) (fly (fly H)) := by
      simp only [fly,Home100.additiveTick]
    rw [← law,splitField]
  have left : addField w.1.2 (rest v.1.2) = v.1.2 :=
    congrArg (fun z : Room => z.1.2) (restore _ _ hv)
  have right : addField w.1.2 (rest u.1.2) = u.1.2 :=
    congrArg (fun z : Room => z.1.2) (restore _ _ hu)
  have balance : addField (rest v.1.2) D = rest u.1.2 := by
    apply cancelField w.1.2
    calc
      _ = addField (addField w.1.2 (rest v.1.2)) D := by
        funext p q
        simp only [addField,jadd,nadd,add_assoc]
      _ = _ := by rw [left,travel,right]
  refine ⟨travel,balance,?_,sameTotals C hc hr m⟩
  intro zero
  change rest u.1.2 ≠ rest v.1.2 at diff
  apply diff
  rw [← balance,zero]
  funext p q
  simp [addField,jadd,nadd,zeroJ]

end Seeker.Persistence270
