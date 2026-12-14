/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-13; not gated, not reviewed, not proposed for landing)
name: APFSib_E4_is_the_only_network_of_eight_crosses_over_at_most_two_things_that_halves_is_read_by_two_in_quarter_turns_turns_one_mark_at_a_time_and_has_the_half_turn
title: E4 is the only network of eight crosses over at most two things that halves, is read by two in quarter turns,
 turns one mark at a time and has the half turn
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences are read from FOUNDATION_INPUTS 2026-12-13.1; none is used here.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-13 17:17 Pacific, "add to lean...derive the twins from the calculus..." (a
 direction; not a ruling), on Sib 424's finding by SAT. Used: this packet's definitions and theorem files.
status: PROVED (standard axioms or fewer). No definitions. The search is run by the kernel (decide +kernel, the
 kernel's own check), in sixteen pieces, one for each least way; the pieces are elaborated one after another
 (Elab.async false) so the kernel's memory is freed between them.
statement: in words.
 1. searchE4_eight_from_0 to searchE4_eight_from_15: the E4 search passes for every sorted list of ways whose least
    way is 0, ..., 15.
 2. searchE4_eight: the E4 search passes.
 3. e4_is_the_only_eight: every network of eight marks, each a cross over at most two things, that halves, is read
    by two in quarter turns, turns one mark at a time and has the half turn, is E4 with its marks renamed.
 4. e4_is_the_only_eight_and_meets_all: and E4 does meet all of these.
note: What it shows. Under S, with crosses over at most two things, eight marks allow one network: E4. Under the
 twins or the counts alone they allow more (this packet's search folder). No lane. No claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of
 their clauses, is discharged.
-/
import Theorems.Thm_APFSib_if_the_E4_search_passes_every_eight_mark_network_of_crosses_over_at_most_two_things_that_meets_all_is_E4_renamed
import Theorems.Thm_APFSib_no_network_of_seven_marks_or_fewer_halves_is_read_by_two_in_quarter_turns_turns_one_mark_at_a_time_and_has_the_half_turn_so_E4s_eight_are_the_least
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option Elab.async false

namespace APFSib.EightMarks

/-- The search passes for the lists of ways starting with 0. -/
theorem searchE4_eight_from_0 : ((sortedLists 3 0).map (0 :: ·)).all (searchE4Body 8) = true := by
  decide +kernel

/-- The search passes for the lists of ways starting with 1. -/
theorem searchE4_eight_from_1 : ((sortedLists 3 1).map (1 :: ·)).all (searchE4Body 8) = true := by
  decide +kernel

/-- The search passes for the lists of ways starting with 2. -/
theorem searchE4_eight_from_2 : ((sortedLists 3 2).map (2 :: ·)).all (searchE4Body 8) = true := by
  decide +kernel

/-- The search passes for the lists of ways starting with 3. -/
theorem searchE4_eight_from_3 : ((sortedLists 3 3).map (3 :: ·)).all (searchE4Body 8) = true := by
  decide +kernel

/-- The search passes for the lists of ways starting with 4. -/
theorem searchE4_eight_from_4 : ((sortedLists 3 4).map (4 :: ·)).all (searchE4Body 8) = true := by
  decide +kernel

/-- The search passes for the lists of ways starting with 5. -/
theorem searchE4_eight_from_5 : ((sortedLists 3 5).map (5 :: ·)).all (searchE4Body 8) = true := by
  decide +kernel

/-- The search passes for the lists of ways starting with 6. -/
theorem searchE4_eight_from_6 : ((sortedLists 3 6).map (6 :: ·)).all (searchE4Body 8) = true := by
  decide +kernel

/-- The search passes for the lists of ways starting with 7. -/
theorem searchE4_eight_from_7 : ((sortedLists 3 7).map (7 :: ·)).all (searchE4Body 8) = true := by
  decide +kernel

/-- The search passes for the lists of ways starting with 8. -/
theorem searchE4_eight_from_8 : ((sortedLists 3 8).map (8 :: ·)).all (searchE4Body 8) = true := by
  decide +kernel

/-- The search passes for the lists of ways starting with 9. -/
theorem searchE4_eight_from_9 : ((sortedLists 3 9).map (9 :: ·)).all (searchE4Body 8) = true := by
  decide +kernel

/-- The search passes for the lists of ways starting with 10. -/
theorem searchE4_eight_from_10 : ((sortedLists 3 10).map (10 :: ·)).all (searchE4Body 8) = true := by
  decide +kernel

/-- The search passes for the lists of ways starting with 11. -/
theorem searchE4_eight_from_11 : ((sortedLists 3 11).map (11 :: ·)).all (searchE4Body 8) = true := by
  decide +kernel

/-- The search passes for the lists of ways starting with 12. -/
theorem searchE4_eight_from_12 : ((sortedLists 3 12).map (12 :: ·)).all (searchE4Body 8) = true := by
  decide +kernel

/-- The search passes for the lists of ways starting with 13. -/
theorem searchE4_eight_from_13 : ((sortedLists 3 13).map (13 :: ·)).all (searchE4Body 8) = true := by
  decide +kernel

/-- The search passes for the lists of ways starting with 14. -/
theorem searchE4_eight_from_14 : ((sortedLists 3 14).map (14 :: ·)).all (searchE4Body 8) = true := by
  decide +kernel

/-- The search passes for the lists of ways starting with 15. -/
theorem searchE4_eight_from_15 : ((sortedLists 3 15).map (15 :: ·)).all (searchE4Body 8) = true := by
  decide +kernel

/-- 2. The E4 search passes. -/
theorem searchE4_eight : searchE4 8 = true := by
  unfold searchE4
  show (sortedLists 4 0).all (searchE4Body 8) = true
  rw [sortedLists, List.all_flatMap, List.all_eq_true]
  intro P hP
  rw [List.mem_range'_1] at hP
  obtain ⟨_, hP⟩ := hP
  interval_cases P
  exacts [searchE4_eight_from_0, searchE4_eight_from_1, searchE4_eight_from_2, searchE4_eight_from_3, searchE4_eight_from_4, searchE4_eight_from_5, searchE4_eight_from_6, searchE4_eight_from_7, searchE4_eight_from_8, searchE4_eight_from_9, searchE4_eight_from_10, searchE4_eight_from_11, searchE4_eight_from_12, searchE4_eight_from_13, searchE4_eight_from_14, searchE4_eight_from_15]

/-- 3. Every network of eight crosses over at most two things that meets all is E4 renamed. -/
theorem e4_is_the_only_eight (w : Net 8) (hcard : ∀ i, (w i).card ≤ 2) (hM : MeetsAll w) :
    ∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = e4Net :=
  e4_of_searchE4 searchE4_eight w hcard hM

/-- 4. And E4, whose marks are crosses over two things, meets all. -/
theorem e4_is_the_only_eight_and_meets_all :
    ((∀ i, (e4Net i).card ≤ 2) ∧ MeetsAll e4Net) ∧
      ∀ w : Net 8, (∀ i, (w i).card ≤ 2) → MeetsAll w → ∃ τ : Equiv.Perm (Fin 8), relabelNet τ w = e4Net :=
  ⟨⟨by decide, e4_meets_all⟩, e4_is_the_only_eight⟩

end APFSib.EightMarks
