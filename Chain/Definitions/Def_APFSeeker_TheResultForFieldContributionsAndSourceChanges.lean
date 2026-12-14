/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 158
name: APFSeeker_TheResultForFieldContributionsAndSourceChanges
title: Result in the field contributions and source changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 158, Result158.lean and its original source and build records.
statement: A single table fixed before either preparation. A false port routes both laps to the first way. A true port routes the second lap to the second way.
-/
import Theorems.Thm_APFSeeker_the_switch_statements_for_field_contributions_and_source_changes
import Theorems.Thm_APFSeeker_the_numeric_statements_for_field_contributions_and_source_changes

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.TurnWriter

open Seeker.Dispatch (Room)

open Seeker.Trial150 (Complete)

open Seeker.Signal152 (delivered)

open Seeker.Switch158 (relation fullWord)

open Seeker.Clock158 (arrival)

open Seeker.TwoHomes145 (remote)

namespace Seeker.Result158

/-- A single table fixed before either preparation. A false port routes both laps
to the first way. A true port routes the second lap to the second way. -/
def routing (port : Bool) := !port

end Seeker.Result158
