/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_the_full_search_of_four_knocks_reduces_every_binary_eight_to_two_candidates
title: Checking every possible initial list for the four knocks
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: All sixteen leading-pattern cases and the two pieces of the large case.
statement: Every initial list passes the exhaustive check on binary eight-mark candidates.
-/
import Theorems.Thm_APFSeeker_the_wiring_check_succeeds_when_the_first_remaining_pattern_is_one
import Theorems.Thm_APFSeeker_the_wiring_check_succeeds_for_all_other_initial_patterns
import Theorems.Thm_APFSeeker_both_second_update_classes_pass_the_wiring_check

import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Seeker.Force184
open APFSib.EightMarks

theorem head1 : ((sortedLists 3 1).map (1 :: ·)).all test = true :=
  initialOne (by rintro (_ | _); exact off; exact onPart) otherLists

theorem checked : check = true := by
  unfold check
  rw [sortedLists,List.all_flatMap,List.all_eq_true]
  intro p hp
  rw [List.mem_range'_1] at hp
  obtain ⟨_,hp⟩ := hp
  interval_cases p
  exacts [head0, head1, head2, head3, head4, head5, head6, head7, head8, head9, head10, head11, head12, head13, head14, head15]


end Seeker.Force184
