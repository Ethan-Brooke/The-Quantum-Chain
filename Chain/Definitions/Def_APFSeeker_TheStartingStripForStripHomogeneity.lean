/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 159
name: APFSeeker_TheStartingStripForStripHomogeneity
title: Starting strip in the strip homogeneity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 159, StartingStrip159.lean and its original source and build records.
statement: Defines starting strip data for strip homogeneity, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_strip_law_statements_for_perpendicular_strip_reading
import Theorems.Thm_APFSeeker_the_result_statements_for_perpendicular_strip_reading

set_option autoImplicit false

namespace Seeker.StartingStrip159

open APFOne APFOne.Quarter APFOne.TubesInSpace APFOne.TilingUnderH

open APFPaper1.Continuation Seeker.Rect616 Seeker.Patterns139 Seeker.Incidence139

open Seeker.StripRead147 (pattern covered everyHorizontal)

open APFPaper6.TurnRule3 (V3)

def aligned : ℤ → ℤ := fun _ => 0

def shiftAt (s x : ℤ) : ℤ := if x = s then 1 else 0

end Seeker.StartingStrip159
