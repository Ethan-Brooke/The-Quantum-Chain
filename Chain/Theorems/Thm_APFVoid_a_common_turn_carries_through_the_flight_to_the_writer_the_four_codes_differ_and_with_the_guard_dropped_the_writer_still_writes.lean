/-
APF Foundation Ledger — research row (carried by the builder, 2026-12-21; not gated, not an installed count change)
name: APFVoid_a_common_turn_carries_through_the_flight_to_the_writer_the_four_codes_differ_and_with_the_guard_dropped_the_writer_still_writes
title: A common turn carries through the flight to the writer, the four codes differ, and with the guard dropped the writer still writes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; carried on the
 author's "Yes - proceed as advised" of 15:00. Definitions and theorems stand in separate files, and the raised
 compute limits, not needed, are dropped; no statement is changed.
status: PROVED (standard axioms).
statement: in words.
 1. A number of coupled turns runs on the original keys and turns the field that many quarter turns.
 2. The turn commutes with the flight and the writer's reading.
 3. The four phases give four different readings at the port and at the writer, none nought at the writer.
 4. Where the writer is live, the original service runs and the full carried task holds.
 5. Controls: with the mark guard dropped, the flight and the write run whatever the marks say; and one common word
    that runs from equal grids and books ends in equal grids and books.
note: The turn rotates the reference and the carrier together.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheHeldModulatorSentThroughTheSecondPortOfWriter093ItsFlightItsGateItsWordsAndItsMeasuredReadings
import Theorems.Thm_APFVoid_from_the_occupied_093_reference_one_packet_reaches_the_second_port_after_twelve_ticks_and_the_writer_after_eighteen_with_the_site_and_the_rest_apart

set_option autoImplicit false

namespace Astra.PortDelivery093

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWays (Joint2)

open APFPaper6.TwoWaysGrid (JField gainPair zeroJ)

open APFOne.TicksBeforePair (site)

open APFOne.LoadedInlet (fly)

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TurnWriter (knock writer writeServe pairKey)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Trial150 (LocalWord)

open Seeker.Lineage091 (atSix91 sixRuns91)

open Seeker.Ports093 (port93)

open Seeker.Derivation (sameWord)

open Seeker.Relay196 (bank present)

open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

open Astra.PortFlight093

theorem spin (k : ℕ) (s : Room) :
    Executes step (turns k) s (spun k s) ∧ charge (turns k) ⊆ keys ∧
    (spun k s).1.2 = turnField^[k] s.1.2 := by
  induction k with
  | zero => exact ⟨rfl,Finset.empty_subset _,rfl⟩
  | succ n ih =>
    have next : spun (n+1) s = act knock (spun n s) := Function.iterate_succ_apply' .. 
    rw [turns,charge_append,next,Function.iterate_succ_apply' turnField]
    exact ⟨(executes_append step _ _ _ _).2 ⟨_,ih.1,_,⟨trivial,rfl⟩,rfl⟩,
      Finset.union_subset ih.2.1 Seeker.Past245.spinCost,congrArg turnField ih.2.2⟩

theorem evalTurn (n : ℕ) (F : JField) (q : V3) :
    (turnField^[n] F) site q = turnJ^[n] (F site q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' turnJ]
    exact congrArg turnJ ih

theorem filterTurn (n : ℕ) (F : JField) :
    writerAt 2 (turnField^[n] F) = turnJ^[n] (writerAt 2 F) := by
  have commute (A : JField) : fly (turnField A) = turnField (fly A) :=
    Seeker.Source242.moveTurn 0 3 (0,0) A
  have proj (j : Joint2) : gainPair false (turnJ j) = turnJ (gainPair false j) := by
    apply Prod.ext <;> apply Num4.ext <;>
      simp [gainPair,turnJ,turnInPlace,uTurn,qmul]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' turnJ,← ih]
    change gainPair false (fly (fly (turnField _)) site site) = _
    rw [commute,commute]; exact proj _

theorem codes (p q : Fin 4) :
    ((turnJ^[p.val] measuredPort).1.y = (turnJ^[q.val] measuredPort).1.y ∧
     (turnJ^[p.val] measuredPort).1.z = (turnJ^[q.val] measuredPort).1.z ↔ p=q) ∧
    (turnJ^[p.val] measuredWrite = turnJ^[q.val] measuredWrite ↔ p=q) ∧
    turnJ^[p.val] measuredWrite ≠ zeroJ := by fin_cases p <;> fin_cases q <;> decide +kernel

theorem service (C : NNReal) (hr : Respects C) (s : Room) (live : writerAt 2 s.1.2 ≠ zeroJ) :
    Executes step sameWord.val.2 s (finish s) ∧ Seeker.Return.satisfies C hr (finish s) := by
  have wrote : step gTwo gTwo (writer site) (atSix91 s) (written s) := ⟨live,rfl⟩
  have key : (written s).1.1 (pairKey site) = true := by
    change Function.update (atSix91 s).1.1 (pairKey site) true (pairKey site) = true
    exact Function.update_self ..
  exact ⟨(executes_append step Seeker.Coupling.motion (writeServe site) _ _).2
    ⟨_,(sixRuns91 _ _).1.mpr rfl,_,wrote,(ServingMotion.executes_iff site _ _).2 ⟨key,rfl⟩⟩,
    FamilyRepair.established C hr site _ key⟩

/-- Deleting the mark guard leaves a successful carrier flight even on the cancelling
    preparation. No single common native word can give different fields on two executions
    from the same starting grid and book. -/
theorem bypass (C : NNReal) (hr : Respects C) (s : Room) (grid : s.1.2 = seed) :
    Executes step ((laps101 4).append sameWord.val.2) s (finish (room101 4 s)) ∧
    Seeker.Return.satisfies C hr (finish (room101 4 s)) := by
  have h : writerAt 2 (room101 4 s).1.2 = measuredWrite := by
    change writerAt 6 s.1.2 = _
    rw [grid]; exact delayedWriter
  have svc := service C hr _ (h ▸ (codes 0 0).2.2)
  exact ⟨(executes_append step _ _ _ _).2 ⟨_,lapRun101 _ _,svc.1⟩,svc.2⟩

theorem commonWord {x y : Room} {g : Ctx} (w : Word Fr gTwo g) {u v : St g}
    (base : x.1 = y.1) (one : Executes step w x u) (two : Executes step w y v) :
    u.1 = v.1 := Seeker.WordGrid138.sameGrid w base one two

end Astra.PortDelivery093
