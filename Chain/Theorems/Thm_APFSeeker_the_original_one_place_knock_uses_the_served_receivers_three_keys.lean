/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 132
name: APFSeeker_the_original_one_place_knock_uses_the_served_receivers_three_keys
title: The original one-place knock executes, keeps exactly its place's record and preserves the whole served task
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 132. Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, trial 089's served and settled finish, the two native knock wires and their exact kept sets.
statement: On the original served and settled receiver, either native knock preserves all carried readings. The fragment keeps precisely the selected place key, already paid by the original serving history.
-/
import Definitions.Def_APFSeeker_TheOriginalFullOnePlaceKnockOnTheSettledReceiver
import Theorems.Thm_APFSeeker_trial_091_six_ticks_at_no_added_address_the_home_reading_that_opens_the_writer_the_named_return_and_the_suppliers_they_use
import Theorems.Thm_APFSib_on_the_original_occupant_the_coupled_knock_keeps_the_two_cell_records_the_original_word_keeps_so_the_AT51_route_is_empty_and_the_drawn_cells_keep_every_reading

set_option autoImplicit false
open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (twoModulators knockFirstWire knockSecondWire sideAt)
open APFOne.OccupiedFlight (charge)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Return (satisfies)
open Seeker.Domain089 (afterService89 retainedOwn89)

namespace Seeker.Knock132

theorem nativeRuns (k : Fin 2) (s : Room) :
    Executes step (nativeWord k) s (after k s) := by
  have h := APFMark.Wired.each_knock_is_one_wire_of_the_context_of_two s.2
  refine ⟨after k s, ⟨trivial, Prod.ext rfl ?_⟩, rfl⟩
  fin_cases k
  · exact h.1.symm
  · exact h.2.symm

theorem nativeCharge (k : Fin 2) : charge (nativeWord k) = {inrE gTwo k} := by
  have h := APFMark.KeptOfTwo.each_knock_keeps_exactly_its_own_places_record
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators
    (.wire twoModulators (if k = 0 then knockFirstWire else knockSecondWire))).map (inrE gTwo) ∪ ∅ = _
  fin_cases k
  · change (APFMark.Words.keptFrag _ _ _ (.wire twoModulators knockFirstWire)).map (inrE gTwo) ∪ ∅ = {(inrE gTwo) 0}
    rw [h.1, Finset.map_singleton, Finset.union_empty]
  · change (APFMark.Words.keptFrag _ _ _ (.wire twoModulators knockSecondWire)).map (inrE gTwo) ∪ ∅ = {(inrE gTwo) 1}
    rw [h.2, Finset.map_singleton, Finset.union_empty]

theorem nativeCost (k : Fin 2) : charge (nativeWord k) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators _)) ∪ ∅ ⊆ keys
  simpa only [Finset.union_empty] using Seeker.Dispatch.wireCost
    (if k = 0 then knockFirstWire else knockSecondWire)

/-- The original keeper drew the two own cells and the original settling sweep preserves their values. -/
theorem ownAtSettlement (m : Memory) (i : Fin 2) : value ((afterService89 m).2.1 i) = true := by
  have sweep (l : List (Fin 8)) (s : Room) : value ((Return.settle l s).2.1 i) = value (s.2.1 i) := by
    induction l generalizing s with
    | nil => rfl
    | cons k l ih =>
      change value ((Return.settle l (Return.update k s)).2.1 i) = _
      rw [ih]
      fin_cases i <;> rfl
  exact (sweep Return.order _).trans (retainedOwn89 m i)

theorem keepTask (C : NNReal) (hr : Respects C) (k : Fin 2) (s : Room)
    (own : ∀ i : Fin 2, value (s.2.1 i) = true)
    (met : satisfies C hr s) : satisfies C hr (after k s) := by
  have h := APFSib.OriginalReEntry.each_knock_keeps_the_own_cells s.2
  have same : (afterMem k s.2).1 = s.2.1 := by
    fin_cases k
    · exact h.1
    · exact h.2
  intro t ht
  have ok := met t ht
  obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
  change d.val s = true at ok
  change d.val (after k s) = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d
    exact ok
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp inside
    change sideAt twoModulators.dims twoModulators.content i (afterMem k s.2) = true
    unfold sideAt
    have paid : value ((afterMem k s.2).1 i) = true := by
      rw [same]
      exact own i
    simp only [paid, Bool.true_or]

theorem taskAt (C : NNReal) (hr : Respects C) (k : Fin 2) (m : Memory)
    (met : satisfies C hr (afterService89 m)) : satisfies C hr (after k (afterService89 m)) :=
  keepTask C hr k (afterService89 m) (ownAtSettlement m) met

end Seeker.Knock132
