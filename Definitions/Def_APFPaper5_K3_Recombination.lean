/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K3_Recombination
title: The recombination record of two held components: the cost of a weighted combination of them
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33:1808-1832 (Global-phase kernel theorem; "relative orientation remains
 represented whenever it changes a later recombination record. Only the diagonal common action is
 record-null"). Author's direction of 2026-11-13: follow the Supplement's route.
standing: a DEFINITION on a supplied cost of combinations. It reads a record as the cost of recombining two
 components. That every record is of this kind is not claimed.
statement: recombinationRecord cost a b x y is cost (a • x + b • y).
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Defs

set_option autoImplicit false
namespace APFPaper5.K3

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The cost of recombining two held components with real weights. -/
def recombinationRecord (cost : V → ℝ) (a b : ℝ) (x y : V) : ℝ := cost (a • x + b • y)

end APFPaper5.K3
