/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_clock_probe_statements_for_signed_circuit_records
title: Clock probe in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, ClockProbe140.lean and its original source and build records.
statement: Establishes clock probe results for signed circuit records, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheClockProbeForSignedCircuitRecords

set_option autoImplicit false

namespace Seeker.ClockProbe140

open APFPaper1.Continuation APFOne LawsOfForm APFMark.Inside

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Families090 (cellTest90 cellTestRuns90 cellTestKeys90)

open Seeker.ClockWire140 Seeker.HeldClock140

open Seeker.Domain089 (context89)

open Seeker.Return (satisfies)

theorem portBit (s : Room) (k : Fin 2) (p i : Bool) :
    let r := context89 s.2 k
    let pair := if p then other r else now r
    value (s.2.2 (port k p i)) = if i then pair.2 else pair.1 := by
  fin_cases k <;> cases p <;> cases i <;> rfl

theorem probeRuns (j : Fin 18) (s : Room) (h : value (s.2.2 j) = true) :
    Executes step (cellTest90 j) s (readEnd j s) := by
  have draw : runWire _ (APFMark.Words.bringIn twoModulators j) s.2 = (readEnd j s).2 := by
    apply Prod.ext
    · funext i
      exact a_cell_off_the_list_drawn_is_that_cell _ s.2 j
    · exact funext (a_cell_off_the_list_drawn_is_that_cell _ s.2)
  exact ⟨readEnd j s,⟨trivial,Prod.ext rfl draw.symm⟩,readEnd j s,⟨h,rfl⟩,rfl⟩

theorem readTask (j : Fin 18) (s : Room) (h : value (s.2.2 j) = true)
    (C : NNReal) (hr : Respects C) (met : satisfies C hr s) : satisfies C hr (readEnd j s) := by
  intro t ht
  have ok := met t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val s = true at ok
  change d.val (readEnd j s) = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d; exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    change sideAt twoModulators.dims twoModulators.content i (readEnd j s).2 = true
    unfold sideAt
    have on : value ((readEnd j s).2.1 i) = true := h
    simp only [on,Bool.true_or]

theorem fullProbe (C : NNReal) (x s : Room) (w : Word Fr gTwo gTwo) (j : Fin 18)
    (run : Executes step w x s) (paid : charge w = keys) (ad : InClass C gTwo x ⟨gTwo,w⟩) :
    charge (w.append (cellTest90 j)) = keys ∧
    (InClass C gTwo x ⟨gTwo,w.append (cellTest90 j)⟩ ↔ value (s.2.2 j) = true) := by
  have cost := cellTestKeys90 j
  have total : charge (w.append (cellTest90 j)) = keys := by
    rw [charge_append,paid,Finset.union_eq_left.mpr cost]
  have capOk := ad.2
  change calibration gTwo (charge w) ≤ cap C gTwo at capOk
  rw [paid] at capOk
  refine ⟨total,?_⟩
  constructor
  · intro yes
    obtain ⟨⟨v,e⟩,capAll⟩ := (Close124.fitsAfter C w run (cellTest90 j)).mp yes
    apply (cellTestRuns90 C s j).mp
    exact ⟨⟨v,e⟩,le_trans (Nat.cast_le.mpr (Finset.card_le_card cost)) capOk⟩
  · intro h
    apply (Close124.fitsAfter C w run (cellTest90 j)).mpr
    rw [paid,Finset.union_eq_left.mpr cost]
    exact ⟨⟨_,probeRuns j s h⟩,capOk⟩

end Seeker.ClockProbe140
