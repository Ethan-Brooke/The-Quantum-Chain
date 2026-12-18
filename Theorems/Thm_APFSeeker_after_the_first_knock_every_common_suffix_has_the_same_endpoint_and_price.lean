/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_after_the_first_knock_every_common_suffix_has_the_same_endpoint_and_price
title: Any common continuation from the rejoined room has the same full endpoint and the same spent union
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: Any common continuation from the rejoined room has the same full endpoint and the same spent union. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_orders_meet_before_the_second_knock_with_the_first_mark_still_present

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

theorem future {g : Ctx} (m : Memory) (i : Bool) (v : Word Fr gTwo g) (C : NNReal) :
    let p := (cross m i).append v
    (∀ y, Executes step p (src m) y ↔ Executes step v (meet m) y) ∧
    charge p = (charge onset ∪ charge (nativeWord 0)) ∪ charge v ∧
    (InClass C gTwo (src m) ⟨g,p⟩ ↔
      (∃ z, Executes step v (meet m) z) ∧
      calibration gTwo ((charge onset ∪ charge (nativeWord 0)) ∪ charge v) ≤ cap C gTwo) := by
  intro p
  obtain ⟨e,k⟩ := merge m i
  have eq : charge p = (charge onset ∪ charge (nativeWord 0)) ∪ charge v := by
    unfold p
    rw [charge_append,k]
  refine ⟨splitAfter e v,eq,?_⟩
  change ((∃ z, Executes step p (src m) z) ∧ calibration gTwo (charge p) ≤ _) ↔ _
  rw [eq]
  simp only [p,splitAfter e]

theorem noReading {g : Ctx} (m : Memory) (v : Word Fr gTwo g)
    (R : St g → Finset (Rec gTwo) → Prop)
    (y : St g) (run : Executes step v (meet m) y) :
    ¬ ∀ i z, Executes step ((cross m i).append v) (src m) z →
      (R z (charge ((cross m i).append v)) ↔ agrees (arrive m i)) := by
  intro h
  have t := h true y (((future m true v 1).1 y).mpr run)
  have f := h false y (((future m false v 1).1 y).mpr run)
  rw [(future m true v 1).2.1] at t
  rw [(future m false v 1).2.1] at f
  have e := t.symm.trans f
  have d := (firstContact m).2.2
  by_cases b : agrees (arrive m false)
  · exact d.mp (e.mpr b) b
  · exact b (e.mp (d.mpr b))

end Seeker.Order264
