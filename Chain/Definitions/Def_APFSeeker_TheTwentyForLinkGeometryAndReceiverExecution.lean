/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheTwentyForLinkGeometryAndReceiverExecution
title: Twenty in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Twenty142.lean and its original source and build records.
statement: Defines twenty data for link geometry and receiver execution, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_cone_statements_for_link_geometry_and_receiver_execution
import Theorems.Thm_APFSeeker_the_geometry_statements_for_link_geometry_and_receiver_execution

set_option autoImplicit false

namespace Seeker.Native142

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open Seeker.Geometry142 (link)

def probe : V3 := ⟨0,-5,-5⟩

end Seeker.Native142
