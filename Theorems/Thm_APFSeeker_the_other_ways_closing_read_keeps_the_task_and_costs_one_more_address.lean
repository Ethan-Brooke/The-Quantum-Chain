/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_other_ways_closing_read_keeps_the_task_and_costs_one_more_address
title: The first-way closing make and read keep the original B06 task and add exactly one key to the fourth-address history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original whole-word admission, the native first and second way makings.
status: Original supplied world. The closing query is a chosen native extension.
statement: Either first side at the live frontier is available as a separate continuation. The original fourth entry is retained, the original task is kept, and the whole paid address union is explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheOtherWaysClosingRead
import Theorems.Thm_APFSeeker_the_incoming_field_selects_the_fourth_address_record_on_the_original_served_trial
import Theorems.Thm_APFSeeker_the_fourth_address_gates_a_change_on_the_original_receiver

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Record119 (bit read)
open Seeker.Radius102 (test probeKey elapsed)
open Seeker.Reuse116 (prefixWord finish depth)
open Seeker.Price086 (bill86)
open Seeker.Return (satisfies)

namespace Seeker.Close124

theorem run (p : V3) (s : Bool) (z : Room) (gate : TwoWaysGrid.openFirstAt p s z.1.2) :
    Executes step (close p s) z (result p s z) := by
  have on : (result p s z).1.1 (entry p s) = true := Function.update_self ..
  exact ⟨_,⟨gate,rfl⟩,_,⟨on,rfl⟩,rfl⟩

theorem distinct (p q : V3) (s : Bool) :
    key p s ∉ insert (probeKey .first q) keys := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  simp [key,entry,probeKey,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec,TwoWaysGrid.recAt]

theorem price (p : V3) (s : Bool) : charge (close p s) = {key p s} := by
  simp [close,key,entry,charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf,inlE]

theorem retains (p q : V3) (s : Bool) (z : Room) :
    (result p s z).1.1 (entry p s) = true ∧ bit q (result p s z) = bit q z := by
  refine ⟨Function.update_self ..,?_⟩
  change Function.update z.1.1 (entry p s) true (Record119.entry q) = z.1.1 (Record119.entry q)
  exact Function.update_of_ne (by simp [entry,Record119.entry,TiedGrid.wayRec,TwoWaysGrid.recAt]) ..

theorem served (C : NNReal) (hr : Respects C) (p : V3) (s : Bool)
    (z : Room) (met : satisfies C hr z) : satisfies C hr (result p s z) := by
  intro t ht
  have ok := met t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val z = true at ok
  change d.val _ = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d
    change Function.update z.1.1 (entry p s) true (TiedGrid.pairRec (0,0) site false) = true
    rw [Function.update_of_ne (by simp [entry,TiedGrid.pairRec,TiedGrid.wayRec])]
    exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    exact ok

theorem fitsAfter (C : NNReal) {x z : Room} (w : Word Fr gTwo gTwo)
    (reached : Executes step w x z) {t : Ctx} (u : Word Fr gTwo t) :
    InClass C gTwo x ⟨t,w.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (charge w ∪ charge u) ≤ cap C gTwo := by
  change ((∃ v, Executes step (w.append u) x v) ∧ calibration gTwo (charge (w.append u)) ≤ _) ↔ _
  rw [charge_append]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨v,whole⟩
    obtain ⟨s,pre,tail⟩ := (executes_append step _ _ _ _).mp whole
    have eq := (Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ reached)
    exact ⟨v,eq ▸ tail⟩
  · rintro ⟨v,go⟩
    exact ⟨v,(executes_append step _ _ _ _).mpr ⟨_,reached,go⟩⟩

end Seeker.Close124
