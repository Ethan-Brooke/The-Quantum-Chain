/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_TheSignedSourcesForMatchedCircuitTests
title: Signed sources in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, SignedSources151.lean and its original source and build records.
statement: Constants stand for additional sources whose values stay fixed over the observed runs.
-/
import Theorems.Thm_APFSeeker_the_identify_statements_for_modulator_identification
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false

namespace Seeker.SignedSources151

open LawsOfForm

open Interface149 (Phase)

open Identify150 (Source sourceValue switched reached eightWiring)

/-- Constants stand for additional sources whose values stay fixed over the observed runs. -/
abbrev Code := Bool ⊕ Source

def evalCode : Code → Phase → Fin 5 → Bool
  | .inl c, _, _ => c
  | .inr src, p, t => sourceValue (switched p) (reached p t) src

end Seeker.SignedSources151
