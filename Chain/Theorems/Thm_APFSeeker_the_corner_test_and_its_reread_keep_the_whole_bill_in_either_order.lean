/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_the_corner_test_and_its_reread_keep_the_whole_bill_in_either_order
title: The same delayed corner is made and reread in either order with the entire spent prefix
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: The same delayed corner is made and reread in either order with the entire spent prefix. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_either_order_can_feed_either_of_the_two_installed_corner_preparations

set_option autoImplicit false

namespace Seeker.Order264

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord)
open Seeker.Past245 (W)
open Seeker.Knock132 (nativeWord after)
open Seeker.Contact249 (choose upper)
open Seeker.Past245 (twiceHere)
open Seeker.Timing247 (onset captured)
open Seeker.Arrival255 (src delay later)
open Seeker.Start256 (pause atTime savedBit watch remaining splitAfter)
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Write259 (cleared focused)
open Seeker.Probe262 (gate ask spent)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.FieldLap130 (lap)
open Seeker.Match128 (six)

open Seeker.Home263 (start)
open Seeker.Fork240 (joined hit probe readout endRoom extra fourKeys)

theorem offered (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i t : Bool) :
    ((∃ z, Executes step (cornerTest m i t) (src m) z) ↔ t = false) ∧
    (InClass C gTwo (src m) ⟨gTwo,cornerTest m i t⟩ ↔ t = false ∧ 4 ≤ cap C gTwo) := by
  have e : (∃ z, Executes step (cornerTest m i t) (src m) z) ↔ t = false := by
    simp only [cornerTest,splitAfter (toBoth m i t).1]
    exact (Fork240.admitsReadout (Home263.service C hc hr m t false).2.1.1).trans
      (Home263.assay m t false)
  refine ⟨e,?_⟩
  change ((∃ z, Executes step (cornerTest m i t) (src m) z) ∧
    calibration gTwo (charge (cornerTest m i t)) ≤ _) ↔ _
  rw [e,(cornerBill C hc hr m i t).2,Fork240.probeCharge.2]

theorem retain (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (i : Bool) :
    let s := joined (ready (start m false false))
    let v := act hit s
    s.1.1 extra = false ∧
    Executes step probe s v ∧ v.1.1 extra = true ∧
    history C hr (src m) (cornerTest m i false) (endRoom v) fourKeys 4 := by
  intro s v
  obtain ⟨a,b,c,r⟩ := Home263.readBack C hc hr m false
  have h := r.1
  rw [Home263.testRoute,splitAfter (Home263.toLaunch m false false)] at h
  have e : Executes step (cornerTest m i false) (src m) (endRoom v) :=
    (executes_append step _ _ _ _).mpr ⟨_,(toBoth m i false).1,h⟩
  have k := (cornerBill C hc hr m i false).2
  exact ⟨a,b,c,⟨e,r.2.1,k,Relative225.price C _ _ _ e _ k 4 Fork240.probeCharge.2⟩⟩

end Seeker.Order264
