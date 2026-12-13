/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_the_clock_wire_statements_for_signed_circuit_records
title: Clock wire in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, ClockWire140.lean and its original source and build records.
statement: Establishes clock wire results for signed circuit records, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheClockWireForSignedCircuitRecords

set_option autoImplicit false

namespace Seeker.ClockWire140

open APFPaper1.Continuation APFOne LawsOfForm APFMark.Inside

open APFOne.OccupiedFlight (charge)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Domain089 (context89)

open Seeker.Return (satisfies)

open Seeker.HeldClock140

open APFPaper5.K1.SideAndRing (held)

theorem wireEffect (k : Fin 2) (s : Room) :
    runWire twoModulators.dims (wire k) s.2 = (finish k s).2 := by
  apply Prod.ext
  · exact funext (a_listed_cell_drawn_is_that_cell _ s.2)
  · funext j
    change drawCell _ _ (if select k j then Expr.cross _ else _) =
      if select k j then Form.cross (s.2.2 j) else s.2.2 j
    split
    · exact congrArg Form.cross (a_cell_off_the_list_drawn_is_that_cell _ s.2 j)
    · exact a_cell_off_the_list_drawn_is_that_cell _ s.2 j

theorem runs (k : Fin 2) (s : Room) : Executes step (move k) s (finish k s) :=
  ⟨finish k s, ⟨trivial,Prod.ext rfl (wireEffect k s).symm⟩,rfl⟩

theorem coveredKeys (k : Fin 2) : charge (move k) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (wire k))) ∪ ∅ ⊆ keys
  simpa only [Finset.union_empty] using Seeker.Dispatch.wireCost (wire k)

theorem task (C : NNReal) (hr : Respects C) (k : Fin 2) (s : Room) (h : satisfies C hr s) :
    satisfies C hr (finish k s) := by
  intro t ht
  have ok := h t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val s = true at ok
  change d.val (finish k s) = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d; exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    change Fin 2 at i
    fin_cases k <;> fin_cases i <;> exact ok

theorem rawSlots (k : Fin 2) (s : Room) :
    let r := context89 s.2 k
    let q := context89 (finish k s).2 k
    now q = now r ∧ other q = APFPaper5.K2.Record145.rev (other r) := by
  fin_cases k <;> exact ⟨rfl,rfl⟩

theorem otherRing (k j : Fin 2) (hne : j ≠ k) (s : Room) :
    context89 (finish k s).2 j = context89 s.2 j := by
  fin_cases k <;> fin_cases j <;> first | contradiction | (apply Prod.ext; exact rfl; funext i; fin_cases i <;> rfl)

private theorem negReading (x : Bool × Bool) : reading (APFPaper5.K2.Record145.rev x) = -reading x := by
  rcases x with ⟨a,b⟩; cases a <;> cases b <;> decide

theorem selective (k : Fin 2) (s : Room) (h : held (context89 s.2 k)) :
    let r := context89 s.2 k
    let q := context89 (finish k s).2 k
    reading (now q) = reading (now r) ∧ reading (other q) = -reading (other r) ∧ ¬ held q := by
  intro r q
  obtain ⟨hn,ho⟩ := rawSlots k s
  have kept : reading (now q) = reading (now r) := congrArg reading hn
  have flipped : reading (other q) = -reading (other r) := (congrArg reading ho).trans (negReading _)
  exact ⟨kept,flipped,fun hq => (noSelectiveFlip r q h hq kept).2 flipped⟩

end Seeker.ClockWire140
