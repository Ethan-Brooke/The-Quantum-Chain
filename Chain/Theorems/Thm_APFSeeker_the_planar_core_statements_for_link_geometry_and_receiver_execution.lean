/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_planar_core_statements_for_link_geometry_and_receiver_execution
title: Planar core in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, PlanarCore142.lean and its original source and build records.
statement: Establishes planar core results for link geometry and receiver execution, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_ThePlanarCoreForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.PlanarTrial142

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Trial142 (context tick reached flight flightRun flightCharge carried physicalField served uniqueEnd)

open Seeker.TrialField140 (liftRoom)

open Seeker.Interference142 (pickup detector)

open Seeker.Domain089 (afterService89)

open Seeker.Pair083 (named83)

open Seeker.Dispatch (keys)

open Seeker.Return (satisfies)

private theorem pickOpen (A : Flux) (k : Fin 2) :
    runsQO pick (inlet (liftRoom (Patterns139.links A) (served k))) := by
  change TwoWaysGrid.openFirstAt pickup false (reached 6 _).1.1.2
  rw [physicalField]
  exact Pickup142.openPickup A

theorem toMid (A : Flux) (k : Fin 2) :
    let x := liftRoom (Patterns139.links A) (served k)
    Executes stepQO throughPickup x (mid x) := by
  intro x
  apply (executes_append stepQO _ _ _ _).mpr
  refine ⟨inlet x,flightRun 6 _,(executes_append stepQO _ _ _ _).mpr ?_⟩
  exact ⟨_,⟨_,⟨pickOpen A k,rfl⟩,rfl⟩,flightRun 5 _⟩

private theorem stepField (n : Nat) (v : StQ gTwo) :
    (reached (n+1) v).1.1.2 = APFSib.Links.tickFirstThrough (Trial142.clock n+1)
      (v.1.2.1 (Trial142.clock n+1)) (reached n v).1.1.2 := by
  change APFSib.Links.tickFirstThrough _ ((reached n v).1.2.1 _) _ = _
  rw [(carried n v).2.2]

theorem innerField (u : StQ gTwo) :
    (reached 5 (actQO pick u)).1.1.2 =
    Receiver142.clockLeg u.1.2.1 u.1.1.2 := by
  rw [stepField 4,stepField 3,stepField 2,stepField 1,stepField 0]
  rfl

theorem guard (A : Flux) (k : Fin 2) :
    let x := liftRoom (Patterns139.links A) (served k)
    runsQO catchFr (mid x) ↔ A 0 2 + A 0 1 ≠ 0 := by
  intro x
  change TwoWaysGrid.openFirstAt detector true (reached 5 (actQO pick (inlet x))).1.1.2 ↔ _
  rw [innerField]
  have same : (inlet x).1.2.1 = Patterns139.links A :=
    congrArg Prod.fst (carried 6 x).2.2
  rw [same,Receiver142.reads]
  exact and_iff_right (pickOpen A k)

theorem closeIff (x : StQ (context 5)) (z : StQ gTwo) :
    Executes stepQO close x z ↔ runsQO catchFr x ∧ z = finish x := by
  constructor
  · rintro ⟨_,⟨opened,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩
    exact ⟨opened,rfl⟩
  · rintro ⟨opened,rfl⟩
    have bit : runsQO reread (actQO catchFr x) := by
      change Function.update x.1.1.1 catchKey true catchKey = true
      exact Function.update_self ..
    exact ⟨_,⟨opened,rfl⟩,_,⟨bit,rfl⟩,_,⟨True.intro,rfl⟩,rfl⟩

theorem scanIff (A : Flux) (k : Fin 2) (z : StQ gTwo) :
    let x := liftRoom (Patterns139.links A) (served k)
    Executes stepQO scan x z ↔ A 0 2 + A 0 1 ≠ 0 ∧ z = terminal x := by
  intro x
  rw [scan,executes_append]
  constructor
  · rintro ⟨m,hf,ha⟩
    have e := uniqueEnd _ hf (toMid A k)
    subst m
    obtain ⟨ready,eq⟩ := (closeIff _ _).mp ha
    exact ⟨(guard A k).mp ready,eq⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,toMid A k,(closeIff _ _).mpr ⟨(guard A k).mpr h,rfl⟩⟩

theorem pickupCharge : charge throughPickup = {pickAddr} := by
  have first : charge firstFlight = ∅ := flightCharge 6
  rw [throughPickup,charge_append,fromPickup,charge_append,first,flightCharge]
  simp [charge,Word.single,pick,keptByFragments,keptFrag,TiedGrid.kf,pickAddr,pickKey,inlE]

theorem scanCharge : charge scan = {catchAddr,pickAddr} := by
  rw [scan,charge_append,pickupCharge]
  simp [close,charge,Word.single,catchFr,reread,tick,keptByFragments,keptFrag,
    TiedGrid.kf,catchAddr,catchKey,inlE,context]
  exact Finset.pair_comm _ _

theorem fresh : pickAddr ∉ keys ∧ catchAddr ∉ insert pickAddr keys := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl, ServingMotion.original_records]
  simp [pickAddr,catchAddr,pickKey,catchKey,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec,
    TwoWaysGrid.recAt,pickup,detector,context]

theorem cost : calibration gTwo (insert pickAddr keys) = 4 ∧ calibration gTwo paid = 5 := by
  have old := ServingMotion.exact_bill site
  change (keys.card : NNReal) = 3 at old
  change ((insert pickAddr keys).card : NNReal) = 4 ∧
    ((insert catchAddr (insert pickAddr keys)).card : NNReal) = 5
  rw [Finset.card_insert_of_notMem fresh.2,Finset.card_insert_of_notMem fresh.1]
  push_cast
  rw [old]
  norm_num

theorem ledger (x : StQ gTwo) :
    (mid x).1.1.1 = Function.update x.1.1.1 pickKey true ∧ (mid x).2 = x.2 := by
  have a := carried 5 (actQO pick (inlet x))
  have b := carried 6 x
  refine ⟨a.1.trans ?_,a.2.1.trans b.2.1⟩
  exact congrArg (fun g => Function.update g pickKey true) b.1

theorem finalLedger (x : StQ gTwo) :
    (terminal x).1.1.1 = Function.update (Function.update x.1.1.1 pickKey true) catchKey true ∧
    (terminal x).2 = x.2 := by
  obtain ⟨first,marks⟩ := ledger x
  change Function.update (mid x).1.1.1 catchKey true = _ ∧ (mid x).2 = _
  rw [first,marks]
  exact ⟨rfl,rfl⟩

theorem records (A : Flux) (k : Fin 2) :
    let x := liftRoom (Patterns139.links A) (served k)
    x.1.1.1 pickKey = false ∧ x.1.1.1 catchKey = false ∧
    (mid x).1.1.1 pickKey = true ∧ (mid x).1.1.1 catchKey = false ∧
    (terminal x).1.1.1 pickKey = true ∧ (terminal x).1.1.1 catchKey = true := by
  intro x
  have dist : pickKey ≠ catchKey := by decide +kernel
  rw [(ledger x).1,(finalLedger x).1]
  simp only [Function.update_self,Function.update_of_ne dist,Function.update_of_ne (Ne.symm dist)]
  exact ⟨rfl,rfl,True.intro,rfl,True.intro,True.intro⟩

theorem preservesTask (C : NNReal) (hr : Respects C) (x : StQ gTwo)
    (before : satisfies C hr (x.1.1,x.2)) :
    satisfies C hr ((terminal x).1.1,(terminal x).2) := by
  intro t ht
  have ok := before t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val (x.1.1,x.2) = true at ok
  change d.val _ = true
  rcases Finset.mem_insert.mp hd with e | rest
  · subst d
    change (terminal x).1.1.1 (TiedGrid.pairRec (0,0) site false) = true
    rw [(finalLedger x).1,Function.update_of_ne (by simp [catchKey,TiedGrid.pairRec,TiedGrid.wayRec]),
      Function.update_of_ne (by simp [pickKey,TiedGrid.pairRec,TiedGrid.wayRec])]
    exact ok
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp rest
    change APFMark.Inside.sideAt _ _ j (terminal x).2 = true
    rw [(finalLedger x).2]
    exact ok

end Seeker.PlanarTrial142
