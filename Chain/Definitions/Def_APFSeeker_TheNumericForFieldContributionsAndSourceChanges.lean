/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 158
name: APFSeeker_TheNumericForFieldContributionsAndSourceChanges
title: Numeric in the field contributions and source changes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 158, Numeric158.lean and its original source and build records.
statement: Defines numeric data for field contributions and source changes, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_relay_statements_for_native_relay_on_a_fixed_flight

set_option autoImplicit false

open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid

open APFOne APFOne.TurnWriter

open Seeker.Dispatch (Room)

open Seeker.TwoHomes145 (remote)

open Seeker.Field134 (many basis flight out)

open Seeker.Signal152 (delivered)

namespace Seeker.Numeric158

def combine (a b : Num4) : Num4 :=
  ⟨a.r - a.z,a.x + a.y,b.r + b.z,b.x - b.y⟩

end Seeker.Numeric158
