/-
APF Foundation Ledger — private research, Seeker 270
name: APFSeeker_the_two_histories_remain_merged_in_the_original_linked_world
title: Every original frame presentation still merges the histories and a common link table cannot store the missing distinction
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, original APFOne, Raw267, Balance268, Seeker 269 and Sib 594.
statement: Every original frame presentation still merges the histories and a common link table cannot store the missing distinction. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_frame_statements_for_local_frames_and_port_readings
import Theorems.Thm_APFSeeker_the_origin_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_same_original_writer_merges_two_actual_distinct_continuation_classes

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

open APFOne.Quarter (StQ stepQO InClassQO)
open Seeker.Frame154 (present Choices)
open Seeker.Home263 (route)

theorem linksFixed {a b : Ctx} (x : StQ a) (y z : StQ b)
    (u v : Word Fr a b) (hu : Executes stepQO u x y) (hv : Executes stepQO v x z)
    (same : (y.1.1,y.2) = (z.1.1,z.2)) : y = z := by
  have t := (Origin142.keepsLinks u hu).trans (Origin142.keepsLinks v hv).symm
  have h := Prod.mk.inj same
  exact Prod.ext (Prod.ext h.1 t) h.2

theorem presentTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (gs : Choices) (e : Bool) :
    let w := route m true e
    let x := present gs (src m)
    let f := ready (start m true false)
    let y := present gs f
    Executes stepQO w x y ∧ InClassQO C gTwo x ⟨gTwo,w⟩ ∧
    satisfies C hr (y.1.1,y.2) ∧
    history C hr (src m) w f keys 3 ∧
    ∀ {g : Ctx} (v : Word Fr gTwo g), InClassQO C gTwo x ⟨g,w.append v⟩ ↔
      (∃ t, Executes stepQO v y t) ∧ calibration gTwo (keys ∪ charge v) ≤ cap C gTwo := by
  intro w x f y
  obtain ⟨_,_,_,_,_,_,_,_,a,b,_⟩ := Remainder269.boundary C hc hr m e
  refine ⟨(Frame154.runsFrom gs w (src m) y).mpr ⟨_,rfl,a.1⟩,
    (Frame154.admitted C gs (src m) _).mpr b,(Frame154.task C hr gs f site).mpr a.2.1,a,?_⟩
  intro g v
  exact (Frame154.admitted C gs (src m) _).trans ((a.2.2.2.2.2 v).trans
    (and_congr (Frame154.canRun gs v f).symm Iff.rfl))

theorem presentedBefore (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory)
    (gs : Choices) :
    let u := present gs (incoming m true false)
    let v := present gs (incoming m true true)
    let w := present gs (written (start m true false))
    InClassQO C gTwo u ⟨gTwo,Remainder269.test⟩ ∧ ¬ InClassQO C gTwo v ⟨gTwo,Remainder269.test⟩ ∧
    Executes stepQO Write259.make u w ∧ Executes stepQO Write259.make v w := by
  intro u v w
  obtain ⟨_,yes,no,_,a,b,_⟩ := Remainder269.merge C hc hr m
  exact ⟨(Frame154.admitted C gs _ _).mpr yes,fun e => no ((Frame154.admitted C gs _ _).mp e),
    (Frame154.runsFrom gs _ _ _).mpr ⟨_,rfl,_,a,rfl⟩,
    (Frame154.runsFrom gs _ _ _).mpr ⟨_,rfl,_,b,rfl⟩⟩

end Seeker.Persistence270
