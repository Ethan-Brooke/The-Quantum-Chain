/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-05; not gated, not reviewed)
name: APFMark_under_the_check_rule_a_knock_keeps_no_record_where_nothing_is_drawn_keeps_the_marks_where_it_is_drawn_and_so_meets_the_ruling_of_18_November_wherever_it_keeps_none
title: Under the check rule a knock keeps no record where nothing is drawn, keeps the mark's where it is drawn,
 and so meets the ruling of 18 November wherever it keeps none
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-05 08:54 Pacific: "Good - proceed as advised". Rulings
 named, by the records on file: record 112 (an output's record is kept when it is drawn, not while it is only
 held); 21 November 05:37 HST (running the rule keeps no record); record 114 (where a mark is drawn, a knock that
 turns a held difference under it rewrites the mark's record); record 115 (calls 18 and 19: the ruling of 18
 November read of the distinctions together, among held states with the same records kept; held is settled).
 Imported: this seat's check rule (definition, this pass) and row 401.
status: PROVED, of Sib's context with the four outputs listed (rows 394 and 395, SUPPLIED), under the check rule
 (SUPPLIED, a check beside choice (b)). Nothing is derived from the six inputs alone.
statement: in words. A knock is the first modulator's knock.
 1. At a state with nothing drawn, a knock keeps no record. That is record 112 and 21 November 05:37 met.
 2. At a state where the first mark is drawn, a knock keeps the mark's record. That is record 114 met.
 3. A knock never keeps the record of a place of the second modulator.
 4. So, where a knock keeps no record at a held state, it takes no two held states with the same records that
    differ in some distinction to two that agree in every distinction: the ruling of 18 November as record 115
    reads it, met by the knock wherever it is free.
note: Under choice (b), the rule of record, a knock keeps the records of the first mark and its two outputs at
 every state (Sib's row 398, statement 11), against record 112 where they are only held. Under the check rule the
 bill goes with the state. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFMark_TheCheckRuleBesideChoiceBAKnockKeepsAPlacesRecordAtAStateWhenItChangesItsOwnCellOrTurnsWhatLiesUnderItWhileItIsDrawn
import Theorems.Thm_APFMark_where_the_first_mark_is_not_drawn_a_knock_merges_no_two_held_states_with_the_same_records_and_a_places_two_outputs_take_every_pair_of_sides_on_held_states

set_option autoImplicit false

namespace APFMark.TheKnockUnderTheCheckRule

open LawsOfForm APFMark.Inside APFSib.OutputsOnTheList APFSib.TheOutputsOnTheList
  APFSib.AKnockWithTheOutputsListed APFMark.TheCheckRule

/-- **1. At a state with nothing drawn, a knock keeps no record.** -/
theorem at_a_state_with_nothing_drawn_a_knock_keeps_no_record (z : APFMark.Listed.St (5, 17))
    (h : ∀ k : Fin 6, value (z.1 k) = false) : keptAt knockFirstListed z = ∅ := by
  have own := (a_knock_in_this_context_is_the_builders_knock_underneath_and_leaves_every_own_cell z).2
  ext i
  simp only [keptAt, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_or, not_and]
  refine ⟨by rw [own]; exact fun hne => hne rfl, fun hi => ?_⟩
  rw [h i] at hi
  exact absurd hi Bool.false_ne_true

/-- **2. At a state where the first mark is drawn, a knock keeps the mark's record.** -/
theorem where_the_first_mark_is_drawn_a_knock_keeps_its_record (z : APFMark.Listed.St (5, 17))
    (h : value (z.1 (0 : Fin 6)) = true) : (0 : Fin 6) ∈ keptAt knockFirstListed z := by
  refine Or.inr ⟨h, ?_⟩
  change value ((knockFirstListed z).2 0) ≠ value (z.2 0)
  rw [a_knock_turns_the_cell_inside_the_first_mark_over z]
  cases value (z.2 0) <;> decide

/-- **3. A knock never keeps the record of a place of the second modulator.** -/
theorem a_knock_never_keeps_the_record_of_a_place_of_the_second_modulator (z : APFMark.Listed.St (5, 17)) :
    (1 : Fin 6) ∉ keptAt knockFirstListed z ∧ (4 : Fin 6) ∉ keptAt knockFirstListed z ∧
      (5 : Fin 6) ∉ keptAt knockFirstListed z := by
  have own := (a_knock_in_this_context_is_the_builders_knock_underneath_and_leaves_every_own_cell z).2
  have second : ∀ m : Fin 9,
      value ((knockFirstListed z).2 ⟨m.val + 9, by omega⟩) = value (z.2 ⟨m.val + 9, by omega⟩) := by
    intro m
    have h1 := (a_knock_in_this_context_is_the_builders_knock_underneath_and_leaves_every_own_cell z).1
    have h2 := (APFMark.Wired.a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part
      (underneath z)).2
    rw [← h1] at h2
    have h3 := congrArg (fun s : St modulator => value (s.2 m)) h2
    simpa [secondOf, underneath] using h3
  have e9 : value ((knockFirstListed z).2 9) = value (z.2 9) := second 0
  have e13 : value ((knockFirstListed z).2 13) = value (z.2 13) := second 4
  have e17 : value ((knockFirstListed z).2 17) = value (z.2 17) := second 8
  refine ⟨?_, ?_, ?_⟩ <;>
  · rintro (h | ⟨_, h⟩)
    · rw [own] at h
      exact h rfl
    · exact h (by assumption)

/-- **4. So, wherever a knock keeps no record at a held state, it merges no two held states with the same
records.** -/
theorem so_wherever_a_knock_keeps_no_record_it_merges_no_two_held_states_with_the_same_records
    (z z' : APFMark.Listed.St (5, 17))
    (hz : APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath z))))
    (hz' : APFPaper5.K1.SideAndRing.held (readsCell (firstOf (underneath z'))))
    (hrec : ∀ k : Fin 6, value (z.1 k) = value (z'.1 k))
    (hfree : keptAt knockFirstListed z = ∅)
    (h : ∀ i : Fin 6,
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i (knockFirstListed z) =
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i (knockFirstListed z')) :
    ∀ i : Fin 6,
      sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i z =
        sideAt twoModulatorsWithOutputsListed.dims twoModulatorsWithOutputsListed.content i z' := by
  have h0 : value (z.1 (0 : Fin 6)) = false := by
    cases hv : value (z.1 (0 : Fin 6))
    · rfl
    · have := where_the_first_mark_is_drawn_a_knock_keeps_its_record z hv
      rw [hfree] at this
      exact absurd this (Set.notMem_empty _)
  exact APFMark.TheKnockOnHeldStates.where_the_first_mark_is_not_drawn_a_knock_takes_no_two_held_states_with_the_same_records_that_differ_in_a_distinction_to_two_that_agree_in_every_one
    z z' hz hz' hrec h0 h

end APFMark.TheKnockUnderTheCheckRule
