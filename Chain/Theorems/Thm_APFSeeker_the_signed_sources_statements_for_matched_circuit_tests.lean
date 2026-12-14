/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_the_signed_sources_statements_for_matched_circuit_tests
title: Signed sources in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, SignedSources151.lean and its original source and build records.
statement: Establishes signed sources results for matched circuit tests, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheSignedSourcesForMatchedCircuitTests

set_option autoImplicit false

namespace Seeker.SignedSources151

open LawsOfForm

open Interface149 (Phase)

open Identify150 (Source sourceValue switched reached eightWiring)

/-- On the actual twenty tested E4 configurations both inputs are uniquely
identified, even when a gate may draw on a source fixed at either Boolean value. -/
private theorem exhaustive : ∀ (i : Fin 8) (a b : Code),
    (∀ p t, nor2 (evalCode a p t) (evalCode b p t) =
      eightStep (switched p) (reached p t) i) →
    (a = .inr (eightWiring i).1 ∧ b = .inr (eightWiring i).2) ∨
    (a = .inr (eightWiring i).2 ∧ b = .inr (eightWiring i).1) := by
  decide +kernel

theorem classify (i : Fin 8) (a b : Code)
    (h : ∀ p t, nor2 (evalCode a p t) (evalCode b p t) = eightStep (switched p) (reached p t) i) :
    (a = .inr (eightWiring i).1 ∧ b = .inr (eightWiring i).2) ∨
    (a = .inr (eightWiring i).2 ∧ b = .inr (eightWiring i).1) := exhaustive i a b h

end Seeker.SignedSources151
