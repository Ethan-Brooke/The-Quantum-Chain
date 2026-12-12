/-
APF Foundation Ledger — research candidate, 2026-12-10.
name: APFSeeker_TheTwoHistoricalChoicesAndTheirCellTest
title: The old ring test following either choice in the complete original history
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Original Operational106, Double106 and record 161 scope four. Builder 611, Seeker 109 and the unmodified serving process.
status: The original two histories, with the supplied initial memory and all original accounting.
statement: The two tests append the old-key cell probe to the selected original whole history of item 1.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoKnockTrialAndItsOriginalServingCuts
import Definitions.Def_APFSeeker_SharedWordsFromCells90

set_option autoImplicit false
open APFPaper1.Continuation
open Seeker.Families090 (cellTest90)

namespace Seeker.Operational106
def testedAt (hit : Bool) (j : Fin 18) := (history hit).append (cellTest90 j)
def tested (hit : Bool) := testedAt hit 2
end Seeker.Operational106
