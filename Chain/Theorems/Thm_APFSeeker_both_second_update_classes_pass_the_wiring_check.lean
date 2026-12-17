/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_both_second_update_classes_pass_the_wiring_check
title: The two complete second-update classes pass the wiring check
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Exact cut after two synchronous updates in the residual 1,2,4,8 branch.
statement: The kernel checks every continuation in both partitions. It checks all remaining lists starting at pattern one separately.
-/
import Definitions.Def_APFSeeker_TheTwoPartsOfTheEightMarkBranchAtTheSecondUpdate

set_option autoImplicit false

namespace Seeker.Force184
open APFSib.EightMarks

theorem off : piece false = true := by decide +kernel

theorem onPart : piece true = true := by decide +kernel

theorem otherLists : ((sortedLists 3 1).map (1 :: ·)).all remaining = true := by
  decide +kernel

end Seeker.Force184
