/-
APF Foundation Ledger — private research, Seeker 268
name: APFSeeker_the_original_service_and_entire_bill_survive_the_lap_from_the_balanced_room
title: The same balanced room can run the unchanged original service on either clock with the full family and the whole three keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, Home263, Order264, Raw267 and Sib 592.
statement: The same balanced room can run the unchanged original service on either clock with the full family and the whole three keys. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_actual_arrivals_have_opposed_weights_one_to_one_and_nine_to_one
import Theorems.Thm_APFSeeker_one_unpriced_first_lap_takes_the_balanced_entry_to_the_unbalanced_entry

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

theorem trial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i t : Bool) :
    let a := start m true false
    let x := start m t false
    let v := incoming m t false
    let w := written x
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    sameWord.val = ⟨gTwo,Coupling.trial⟩ ∧
    Executes step (toCorner m i true) (src m) a ∧ balanced (here a) ∧
    Executes step (waitFor t) a x ∧ charge (waitFor t) = ∅ ∧
    x.1.1 = a.1.1 ∧ x.2 = a.2 ∧
    InClass C gTwo x sameWord.val ∧ history C hr x Coupling.trial (ready x) keys 3 ∧
    Executes step Coupling.motion x v ∧ step gTwo gTwo (TurnWriter.writer site) v w ∧
    v.1.1 Write259.key = false ∧ w.1.1 Write259.key = true ∧
    history C hr (src m) (through m i t) (ready x) keys 3 ∧
    InClass C gTwo (src m) ⟨gTwo,through m i t⟩ ∧
    (balanced (here x) ↔ t = true) ∧
    (balanced (here v) ↔ t = true) ∧
    (balanced (here w) ↔ t = true) ∧
    (swapJ (here w) = joint (-1,0) (here w) ↔ t = true) ∧
    (cls C w = (alignTwo C hr site).carrier ↔ t = true) := by
  intro a x v w
  obtain ⟨o,p,q,_,u,h,b,k,l,r,g,adm,_,_,_,_,_,_,neg,cl⟩ := Raw267.named C hc hr m i t
  obtain ⟨e,cost⟩ := coalesce m i t
  have ex : Executes step (through m i t) (src m) (ready x) :=
    (executes_append step _ _ _ _).mpr ⟨x,e,h.1⟩
  have pay : charge (through m i t) = keys := by
    rw [through,charge_append,cost,← charge_append]
    exact g.2.2.1
  have payAll := Relative225.price C _ _ _ ex keys pay 3 Fork240.basic
  have hist : history C hr (src m) (through m i t) (ready x) keys 3 :=
    ⟨ex,h.2.1,pay,payAll⟩
  obtain ⟨wait,free,book,marks⟩ := waitRun m t
  obtain ⟨_,_,_,_,_,_,_,_,f,_,_⟩ := weightLaw m true
  obtain ⟨_,_,_,_,_,_,_,_,s,j,y⟩ := weightLaw m t
  exact ⟨o,p,q,(Order264.toBoth m i true).1,f.mpr rfl,wait,free,book,marks,
    u,h,b,k,l,r,hist,payAll.2.1.mpr (g.2.2.2.2.1.mp adm),s,j,y,neg,cl⟩

end Seeker.Balance268
