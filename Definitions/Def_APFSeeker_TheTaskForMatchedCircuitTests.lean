/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_TheTaskForMatchedCircuitTests
title: Task in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, Task151.lean and its original source and build records.
statement: Defines task data for matched circuit tests, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_cells_statements_for_matched_circuit_tests
import Theorems.Thm_APFSeeker_the_profile_statements_for_matched_circuit_tests

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open APFOne.TicksBeforePair (site)

open APFPaper6.TiedGrid (pairRec)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord launch)

open Seeker.Cells151 (residual)

open Seeker.Return (satisfies)

namespace Seeker.Task151

def pairRead : LocalWord := .single (.grid _ (.rdPair (0,0) site false))

abbrev pairBit (s : Room) := s.1.1 (pairRec (0,0) site false)

end Seeker.Task151
