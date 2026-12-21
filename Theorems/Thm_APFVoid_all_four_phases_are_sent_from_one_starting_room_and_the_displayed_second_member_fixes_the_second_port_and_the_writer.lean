/-
APF Foundation Ledger — research row (carried by the builder, 2026-12-21; not gated, not an installed count change)
name: APFVoid_all_four_phases_are_sent_from_one_starting_room_and_the_displayed_second_member_fixes_the_second_port_and_the_writer
title: All four phases are sent from one starting room, and the displayed second member fixes the second port and the writer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; carried on the
 author's "Yes - proceed as advised" of 15:00. Definitions and theorems stand in separate files, and the raised
 compute limits, not needed, are dropped; no statement is changed.
status: PROVED (standard axioms).
statement: in words.
 1. From any room a finite setting of the first ring, on the original keys, reaches any chosen phase and leaves the
    grid as it was.
 2. So all four phases are sent from one starting room, each with the full task at three epsilon, setting included.
 3. On one run, the displayed second member b fixes the second port's reading, (6-10i)b, and the writer's, (4+4i)b.
note: The setting changes only the first ring, before the copy is made. Void's separate check against the original flat
 archive (PortReference093) is not carried: it needs that archive's own environment.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheHeldModulatorSentThroughTheSecondPortOfWriter093ItsFlightItsGateItsWordsAndItsMeasuredReadings
import Theorems.Thm_APFVoid_exactly_one_of_eight_offers_runs_from_the_one_packet_field_and_the_held_phase_reaches_the_second_port_and_the_writer_at_three_epsilon

set_option autoImplicit false

namespace Astra.PortSettings093

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Prepare150 (reached knocks nextPhase atPhase)

open Seeker.Trial150 (LocalWord)

open Seeker.Return (pass order settled)

open Astra.PortDelivery093 Astra.PortGate093

private theorem grid (k : ℕ) (s : Room) : (reached 0 k s).1 = s.1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem settleHeld (s : Room) (p : Fin 4) (h : atPhase 0 s p) :
    atPhase 0 (settled s) p := by
  have step := (Seeker.Return.pairRun order s).2.2.2.1
  change Seeker.Return.L (settled s) = APFOne.GateOrder.run order (Seeker.Return.L s) at step
  change Seeker.Return.L s = _ at h
  change Seeker.Return.L (settled s) = _
  rw [step,h]
  fin_cases p <;> decide +kernel

theorem choose (s : Room) (p : Fin 4) :
    ∃ n : Fin 4, Executes step (tune n) s (tuned n s) ∧ charge (tune n) ⊆ keys ∧
      (tuned n s).1 = s.1 ∧ atPhase 0 (settled (tuned n s)) p := by
  have passData := Seeker.Return.pairRun order s
  obtain ⟨a,ha⟩ := Seeker.Prepare150.phaseExists 0 (settled s) ((Seeker.Raw243.before 0 s).2.2.2.1 0)
  have reach : ∀ a p : Fin 4, ∃ n : Fin 4, nextPhase a n.val = p := by decide +kernel
  obtain ⟨n,hn⟩ := reach a p
  have steps := Seeker.Prepare150.go 0 (settled s) a ha n.val
  rw [hn] at steps
  refine ⟨n,(executes_append step _ _ _ _).2 ⟨_,passData.1,Seeker.Prepare150.runs _ _ _⟩,?_,
    (grid _ _).trans passData.2.2.1,settleHeld _ p steps⟩
  rw [tune,charge_append,passData.2.1,Finset.empty_union]
  exact Seeker.Prepare150.cost _ _

/-- Every phase can be sent from the same complete room, including the named 093 mark
    memory. The finite setting changes only the first ring before the receiver makes its copy. -/
theorem allFour (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) (p : Fin 4) :
    ∃ n : Fin 4, let t := tuned n (start m)
      let dest := portRoom 0 p t
      let w := (tune n).append (whole 0 p)
      t.1 = (start m).1 ∧
      Executes step ((tune n).append (prefixWord 0 p)) (start m) dest ∧
      dest.1.2 APFOne.TicksBeforePair.site (Seeker.Ports093.port93 true) = turnJ^[p.val] measuredPort ∧
      (written dest).1.2 APFOne.TicksBeforePair.site APFOne.TicksBeforePair.site = turnJ^[p.val] measuredWrite ∧
      Executes step w (start m) (finish dest) ∧ InClass C gTwo (start m) ⟨gTwo,w⟩ ∧
      Seeker.Return.satisfies C hr (finish dest) ∧ charge w = keys ∧
      (∀ ε, Seeker.Price086.bill86 ε w = 3*ε) ∧
      ∀ {g : Ctx} (u : Word Fr gTwo g), InClass C gTwo (start m) ⟨g,w.append u⟩ ↔
        (∃ y, Executes step u (finish dest) y) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  obtain ⟨n,run,fee,g,h⟩ := choose (start m) p
  let t := tuned n (start m)
  have same : t = start t.2 := Prod.ext g rfl
  have readyP := preparedAt t p h 0
  obtain ⟨q,offers,paid⟩ := receiver C hc hr t.2
  rw [← same] at offers paid
  have live := (offers 0 q).2 ⟨rfl,rfl⟩
  obtain ⟨⟨y,go⟩,_⟩ := live
  have eq := (selects (side := 0) (p := p) readyP.2.2.2 q).1 (requiresTest readyP.1 go)
  have tag : q = p := eq.2
  subst q
  obtain ⟨pre,port,write,_,full,task,cost,_,_⟩ := paid
  have combined := (executes_append step _ _ _ _).2 ⟨t,run,full⟩
  have bill : charge ((tune n).append (whole 0 p)) = keys := by
    rw [charge_append,cost,Finset.union_eq_right.mpr fee]
  refine ⟨n,g,(executes_append step _ _ _ _).2 ⟨t,run,pre⟩,port,write,combined,
    ⟨⟨_,combined⟩,?_⟩,task,bill,Seeker.Service097.priced97 _ bill,?_⟩
  · change calibration gTwo (charge ((tune n).append (whole 0 p))) ≤ cap C gTwo
    rw [bill]; exact (ServingMotion.admitted_from_start C hc APFOne.TicksBeforePair.site Finset.univ).2
  · intro g' u
    exact future C combined bill u

/-- Compare the actual second displayed member, physical port and writer on one run. -/
theorem physicalTransfer (m : Memory) (p : Fin 4) (h : atPhase 0 (settled (start m)) p) :
    let t := portRoom 0 p (start m)
    let b := Seeker.Relay196.backSigns (Seeker.Relay196.bank (ready 0 (start m)))
    let upper := fun j : APFPaper6.TwoWays.Joint2 => (j.1.y,j.1.z)
    upper (t.1.2 APFOne.TicksBeforePair.site (Seeker.Ports093.port93 true)) =
      complexProduct (6,-10) (b.r,b.x) ∧
    upper (Astra.PortFlight093.writerAt 2 t.1.2) = complexProduct (4,4) (b.r,b.x) := by
  have prep := preparedAt (start m) p h 0
  have display : Seeker.Relay196.backSigns (Seeker.Relay196.bank (ready 0 (start m))) =
      APFSib.Undoing.splitB (Seeker.Frame194.vector (p+1,p)) := (displayed prep.2.2.2).2
  have port := carried m 0 p prep.2.2.1
  dsimp only
  rw [display,port.1,port.2]
  exact ⟨(gains p).1,(gains p).2.1⟩

end Astra.PortSettings093
