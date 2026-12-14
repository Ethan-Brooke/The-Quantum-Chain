/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 158
name: APFSeeker_TheProbeForFieldContributionsAndSourceChanges
title: Probe in the field contributions and source changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 158, Probe158.lean and its original source and build records.
statement: Defines probe data for field contributions and source changes, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_switch_statements_for_field_contributions_and_source_changes

set_option autoImplicit false

open LawsOfForm APFOne APFOne.OccupiedFlight APFPaper1.Continuation

open Seeker.Dispatch (Room keys)

open Seeker.Signal152 (before delivered loaded)

open Seeker.Trial150 (LocalWord Complete)

namespace Seeker.Probe158

def swap (j : Fin 18) : LocalWord := .single (Tap150.switchCell j)

end Seeker.Probe158
