/-
APF Foundation Ledger — private research, Seeker 268
name: APFSeeker_the_old_address_can_screen_the_wait_but_is_not_required_to_do_so
title: The optional home make screens a first lap at the same entry while immediate service remains admitted at three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, Home263, Order264, Raw267 and Sib 592.
statement: The optional home make screens a first lap at the same entry while immediate service remains admitted at three keys. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_service_and_entire_bill_survive_the_lap_from_the_balanced_room
import Theorems.Thm_APFSeeker_the_same_one_lap_leaves_no_home_signal_after_an_early_localized_make
import Theorems.Thm_APFSeeker_an_early_make_changes_the_incoming_sign_status_and_keeps_the_same_complete_finish

set_option autoImplicit false

namespace Seeker.Balance268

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

open Seeker.Write259 (make)

theorem screen (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i : Bool) :
    let x := start m true false
    let y := start m true true
    let init := (toCorner m i true).append make
    let now := init.append Coupling.trial
    let later := init.append ((lap true).append Coupling.trial)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    Executes step (toCorner m i true) (src m) x ∧
    Executes step make x y ∧ Executes step init (src m) y ∧
    InClass C gTwo y sameWord.val ∧ history C hr y Coupling.trial (ready y) keys 3 ∧
    (incoming m true true).1.1 Write259.key = true ∧
    written y = written x ∧ ready y = ready x ∧
    history C hr (src m) now (ready y) keys 3 ∧ InClass C gTwo (src m) ⟨gTwo,now⟩ ∧
    charge later = keys ∧ (¬ ∃ z, Executes step later (src m) z) ∧
    ¬ InClass C gTwo (src m) ⟨gTwo,later⟩ := by
  intro x y init now later
  obtain ⟨o,p,q,_,u,h,_,_,bit,_,_,_,_,_,w,z⟩ := Raw267.earlier C hc hr m true
  have a : Executes step (toCorner m i true) (src m) x := (Order264.toBoth m i true).1
  have b : Executes step make x y := ⟨y,⟨Home263.earlyOpen m true,rfl⟩,rfl⟩
  have e : Executes step init (src m) y :=
    (executes_append step _ _ _ _).mpr ⟨x,a,b⟩
  have good : Executes step now (src m) (ready y) :=
    (executes_append step _ _ _ _).mpr ⟨y,e,h.1⟩
  have subset : charge make ⊆ keys := by
    rw [← Write259.price C hc hr m true,Write259.toRecord,charge_append]
    exact Finset.subset_union_right
  have before : charge (toCorner m i true) ∪ charge Coupling.trial = keys := by
    rw [← charge_append]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,g,_⟩ := Raw267.named C hc hr m i true
    exact g.2.2.1
  have paid : charge now = keys := by
    unfold now init
    rw [charge_append,charge_append,Finset.union_right_comm,before,
      Finset.union_eq_left.mpr subset]
  have delay : charge later = keys := by
    unfold later
    rw [charge_append,charge_append (lap true) Coupling.trial,FieldLap130.cost,Finset.empty_union,
      ← charge_append]
    exact paid
  have loc : y.1.2 = onlyAtJ site site (gainPair false (here x)) := rfl
  have fail : ¬ ∃ v, Executes step later (src m) v := by
    rintro ⟨v,r⟩
    exact blocked y _ loc ⟨v,(Start256.splitAfter e _ _).mp r⟩
  have cost := Relative225.price C _ _ _ good keys paid 3 Fork240.basic
  exact ⟨o,p,q,a,b,e,u,h,bit,w,z,⟨good,h.2.1,paid,cost⟩,
    cost.2.1.mpr (h.2.2.2.2.1.mp u),delay,fail,fun k => fail k.1⟩

end Seeker.Balance268
