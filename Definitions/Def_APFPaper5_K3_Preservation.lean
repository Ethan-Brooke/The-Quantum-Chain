/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFPaper5_K3_Preservation
title: The cost clause of preservation: no admissible turn raises cost
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Author's ruling of 2026-11-12 ("Proceed as advised"), adding to PRESERVATION the clause "no admissible
 turn raises cost".
standing: a NAMED HYPOTHESIS of the K layer. Not a declared input; a derivation is owed.
statement: TurnsNeverRaiseCost Adm cost says that cost after an admissible turn is at most cost before.
-/
import Mathlib.Data.Real.Basic

set_option autoImplicit false
namespace APFPaper5.K3

universe u
variable {S : Type u}

/-- No admissible turn raises cost. -/
def TurnsNeverRaiseCost (Adm : Set (S → S)) (cost : S → ℝ) : Prop :=
  ∀ f ∈ Adm, ∀ s : S, cost (f s) ≤ cost s

end APFPaper5.K3
