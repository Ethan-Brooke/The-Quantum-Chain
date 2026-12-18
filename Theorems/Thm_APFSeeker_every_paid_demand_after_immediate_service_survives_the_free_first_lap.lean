/-
APF Foundation Ledger — private research, Seeker 268
name: APFSeeker_every_paid_demand_after_immediate_service_survives_the_free_first_lap
title: Any fixed later requirements on paid continuations and their installed answers transfer to the unequal branch
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, record 200, Home263, Order264, Raw267 and Sib 592.
statement: Any fixed later requirements on paid continuations and their installed answers transfer to the unequal branch. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_service_and_entire_bill_survive_the_lap_from_the_balanced_room
import Theorems.Thm_APFSeeker_the_same_required_service_can_repeat_on_both_sides_of_the_corner_test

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

open Seeker.Next265 (finish paid)

theorem exactBudget (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i t : Bool) {g : Ctx} (v : Word Fr gTwo g) :
    InClass C gTwo (src m) ⟨g,(through m i t).append v⟩ ↔ paid C m i t v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := trial C hc hr m i t
  exact (h.2.2.2.2.2 v).trans (Next265.budget C hc hr m i t v).symm

theorem transfer (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (i : Bool) (required : WordFrom Fr gTwo → Prop)
    (answer : (u : WordFrom Fr gTwo) → (Dist u.1 → Bool) → Prop)
    (a : ∀ u, required u →
      InClass C gTwo (src m) ⟨u.1,(through m i true).append u.2⟩ ∧
      ∃ x, Executes step u.2 (finish m true) x ∧ answer u (fun d => d.val x)) :
    ∀ u, required u →
      InClass C gTwo (src m) ⟨u.1,(through m i false).append u.2⟩ ∧
      ∃ y, Executes step u.2 (finish m false) y ∧ answer u (fun d => d.val y) := by
  have k := Next265.demands C hc hr m i i required answer (fun u r =>
    ⟨(exactBudget C hc hr m i true u.2).mp (a u r).1,(a u r).2⟩)
  exact fun u r => ⟨(exactBudget C hc hr m i false u.2).mpr (k u r).1,(k u r).2⟩

end Seeker.Balance268
