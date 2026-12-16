/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_the_wiring_check_succeeds_for_all_other_initial_patterns
title: The complete checks for residual patterns starting at zero or above one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The simultaneous update check on each sorted initial class.
statement: Each calculation verifies a disjoint group of remaining held patterns.
-/
import Definitions.Def_APFSeeker_ThePossibleWiringsAtEachStepOfAFourKnockRun

set_option autoImplicit false

namespace Seeker.Force184
open APFSib.EightMarks

theorem head0 : ((sortedLists 3 0).map (0 :: ·)).all test = true := by
  decide +kernel

theorem head2 : ((sortedLists 3 2).map (2 :: ·)).all test = true := by
  decide +kernel

theorem head3 : ((sortedLists 3 3).map (3 :: ·)).all test = true := by
  decide +kernel

theorem head4 : ((sortedLists 3 4).map (4 :: ·)).all test = true := by
  decide +kernel

theorem head5 : ((sortedLists 3 5).map (5 :: ·)).all test = true := by
  decide +kernel

theorem head6 : ((sortedLists 3 6).map (6 :: ·)).all test = true := by
  decide +kernel

theorem head7 : ((sortedLists 3 7).map (7 :: ·)).all test = true := by
  decide +kernel

theorem head8 : ((sortedLists 3 8).map (8 :: ·)).all test = true := by
  decide +kernel

theorem head9 : ((sortedLists 3 9).map (9 :: ·)).all test = true := by
  decide +kernel

theorem head10 : ((sortedLists 3 10).map (10 :: ·)).all test = true := by
  decide +kernel

theorem head11 : ((sortedLists 3 11).map (11 :: ·)).all test = true := by
  decide +kernel

theorem head12 : ((sortedLists 3 12).map (12 :: ·)).all test = true := by
  decide +kernel

theorem head13 : ((sortedLists 3 13).map (13 :: ·)).all test = true := by
  decide +kernel

theorem head14 : ((sortedLists 3 14).map (14 :: ·)).all test = true := by
  decide +kernel

theorem head15 : ((sortedLists 3 15).map (15 :: ·)).all test = true := by
  decide +kernel

end Seeker.Force184
