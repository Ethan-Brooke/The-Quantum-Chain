/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_TheSyntaxForMatchedCircuitTests
title: Syntax in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, Syntax151.lean and its original source and build records.
statement: Defines syntax data for matched circuit tests, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_cells_statements_for_matched_circuit_tests
import Theorems.Thm_APFSeeker_the_series_statements_for_modulator_identification

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight LawsOfForm

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord Complete launch)

open Seeker.Cells151 (residual)

namespace Seeker.Syntax151

def term : Expr := .cross (.cross (.var 0))

def wire : LocalWord := .single (Tap150.post term)

def redraw (s : Room) : Room :=
  Tap150.withZero (.cross (.cross (s.2.1 0))) s

end Seeker.Syntax151
