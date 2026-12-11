/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFPaper5_K1_CrossForm
title: The cross form of a cost on the plane of two exclusive marks
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 Supplement v7.33:271-350 (polarization of a quadratic ledger). The codebank and the Paper 1
 Supplement call the same difference, on families, the interface term.
standing: a DEFINITION on a supplied cost q of combinations. A combination is a pair of real coefficients, one
 along a fixed mark (true) and one along the mark exclusive to it (false).
statement: crossForm q x y is half of what the cost of x and y together exceeds the sum of their costs.
-/
import Mathlib.Data.Real.Basic

set_option autoImplicit false
namespace APFPaper5.K1

/-- Half the excess of the cost of two combinations together over the sum of their costs. -/
noncomputable def crossForm (q : ℝ → ℝ → ℝ) (x y : Bool → ℝ) : ℝ :=
  (q (x true + y true) (x false + y false) - q (x true) (x false) - q (y true) (y false)) / 2

end APFPaper5.K1
