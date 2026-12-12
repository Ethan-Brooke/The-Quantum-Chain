/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_two_drawn_cells_at_the_held_finish_preserve_every_carried_reading_under_repeated_knocks
title: Both drawn cells preserve the original carried readings under repeated coupled knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on whole-word execution and cost. The original two-cell keeper and Sib's original re-entry proof, atom pass 5.
status: Scoped original-world result.
statement: The actual keeper draws both cells. All carried readings and the full carried task persist at every later finite knock count. A room with one drawn cell gives the contrasting second-cell reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSib_on_the_original_occupant_the_coupled_knock_keeps_the_two_cell_records_the_original_word_keeps_so_the_AT51_route_is_empty_and_the_drawn_cells_keep_every_reading
import Theorems.Thm_APFSeeker_trial_091_six_ticks_at_no_added_address_the_home_reading_that_opens_the_writer_the_named_return_and_the_suppliers_they_use

set_option autoImplicit false
open APFOne APFOne.TurnWriter APFOne.TicksBeforePair
open APFMark.Inside (twoModulators)
open Seeker.Derivation (flatFinish flatWrite)
open LawsOfForm (value)

namespace Seeker.Drawn370

/-- The actual keeper has drawn both own cells for any incoming memory. -/
theorem drawn (m : Seeker.Contact.Memory) (i : Fin (twoModulators.dims.1 + 1)) :
    value ((flatFinish m).2.1 i) = true :=
  APFSib.OriginalReEntry.the_original_word_draws_both_cells (flatWrite m).2 i

/-- Equality of each raw carried reading, including the paired grid entry. -/
theorem readings (m : Seeker.Contact.Memory) (k : ℕ) :
    ∀ d ∈ heldTwo site,
      d.val ((act knock)^[k] (flatFinish m)) = d.val (flatFinish m) := by
  obtain ⟨grid, marks⟩ :=
    APFSib.OriginalReEntry.the_drawn_cells_keep_every_reading_the_occupant_carries
      site (flatFinish m) (drawn m 0) (drawn m 1) k
  intro d hd
  rcases Finset.mem_insert.mp hd with rfl | hi
  · exact grid
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hi
    exact marks i

/-- Lift the raw equalities through the original alignment's physical-task map. -/
theorem task (C : NNReal) (hr : Respects C) (m : Seeker.Contact.Memory) (k : ℕ)
    (met : Seeker.Return.satisfies C hr (flatFinish m)) :
    Seeker.Return.satisfies C hr ((act knock)^[k] (flatFinish m)) := by
  intro t ht
  have prior := met t ht
  obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ht
  change d.val (flatFinish m) = true at prior
  change d.val ((act knock)^[k] (flatFinish m)) = true
  exact (readings m k d hd).trans prior

/-- Outside the served sector, one drawn own cell can coexist with a changed reading at the other. -/
theorem oneDrawnControl :
    ∃ x : St gTwo, value (x.2.1 0) = true ∧ value (x.2.1 1) = false ∧
      (dMarksTwo 0).val x = (dMarksTwo 0).val (act knock x) ∧
      (dMarksTwo 1).val x = true ∧ (dMarksTwo 1).val (act knock x) = false := by
  let m : Seeker.Contact.Memory :=
    (fun i => if i = 0 then LawsOfForm.marked else LawsOfForm.Form.blank, fun _ => LawsOfForm.Form.blank)
  exact ⟨APFOne.FirstPairRecord.start site false m, rfl, rfl, rfl, rfl, rfl⟩

end Seeker.Drawn370
