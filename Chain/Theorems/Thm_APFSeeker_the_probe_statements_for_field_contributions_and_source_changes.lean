/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 158
name: APFSeeker_the_probe_statements_for_field_contributions_and_source_changes
title: Probe in the field contributions and source changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 158, Probe158.lean and its original source and build records.
statement: Theorems for probe on the stated source domain.
-/
import Definitions.Def_APFSeeker_TheProbeForFieldContributionsAndSourceChanges

set_option autoImplicit false

open LawsOfForm APFOne APFOne.OccupiedFlight APFPaper1.Continuation

open Seeker.Dispatch (Room keys)

open Seeker.Signal152 (before delivered loaded)

open Seeker.Trial150 (LocalWord Complete)

namespace Seeker.Probe158

private theorem own (n : Fin 4) (sender : Bool) :
    value ((delivered n sender).2.1 0) = true := by
  have wire := (Circuit152.outer (fun j => Circuit152.cell (Circuit152.inlet j)) (before n sender)).2
  change value ((act Circuit152.load (before n sender)).2.1 0) = true
  apply (congrArg (fun m : Fin 2 → Form => value (m 0)) wire).trans
  cases sender with
  | false =>
    change value ((Trial152.sourceEnd n).2.1 0) = true
    rw [Trial152.sourceListed]
    exact Knock132.ownAtSettlement _ 0
  | true =>
    change value ((Knock132.after 0 (Trial152.sourceEnd n)).2.1 0) = true
    rw [Prepare150.ownAfter,Trial152.sourceListed]
    exact Knock132.ownAtSettlement _ 0

theorem physicalSwap (j : Fin 18) (s : Room) :
    Executes step (swap j) s (Tap150.swapped j s) :=
  ⟨_,⟨trivial,(Tap150.swapAction j s).symm⟩,rfl⟩

theorem restore (j : Fin 18) (s : Room) :
    Executes step (swap j) (Tap150.swapped j s) s := by
  simpa only [Tap150.undo] using physicalSwap j (Tap150.swapped j s)

/-- The failed port is a live physical swap followed by a disabled read.
An additional unconditional swap restores the entire starting room. -/
theorem stopped (n : Fin 4) (sender a : Bool)
    (gates : Switch158.Matched (delivered n sender) sender) (mismatch : a ≠ sender) :
    let j := Timed150.j 1 (Gate157.port a)
    let s := delivered n sender
    Executes step (swap j) s (Tap150.swapped j s) ∧
      value (s.2.1 0) = true ∧ value ((Tap150.swapped j s).2.1 0) = false ∧
      ¬ runs Tap150.readZero (Tap150.swapped j s) ∧
      Executes step (swap j) (Tap150.swapped j s) s := by
  intro j s
  have bad : value (s.2.2 j) ≠ true := by
    intro lit
    have run := (Tap150.runIff j s s).mpr ⟨lit,rfl⟩
    exact mismatch (((gates a s).mp run).1)
  have empty : value (s.2.2 j) = false := Bool.eq_false_iff.mpr bad
  refine ⟨physicalSwap j s,own n sender,?_,?_,restore j s⟩
  · exact empty
  · change ¬ value (if (0 : Fin 2) = 0 then s.2.2 j else s.2.1 0) = true
    exact bad

/-- A fixed swap and its inverse remain in budget in the original complete
history. The reversible excursion alone leaves no new bit in any room component. -/
theorem paidRestoration (C : NNReal) (hr : Respects C) (b : Bool) (w : LocalWord)
    (s : Room) (base : Complete C hr b w s) (j : Fin 18) :
    Complete C hr b (w.append ((swap j).append (swap j))) s := by
  apply Trial152.appendPaid C hr b _ _ _ _ base
  · exact (executes_append step _ _ _ _).mpr ⟨_,physicalSwap j s,restore j s⟩
  · have cheap : charge (swap j) ⊆ keys :=
      Finset.union_subset (Dispatch.wireCost (Tap150.swapWire j)) (Finset.empty_subset _)
    rw [charge_append]
    exact Finset.union_subset cheap cheap
  · exact base.2.2.1

end Seeker.Probe158
