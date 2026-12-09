/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K3_PresentRecords
title: The present records of two held components: the two costs and the plain recombination
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper5_K3_TwoComponents. Paper 5 Supplement v7.33:1617-1650 ("first-order local completeness
 keeps both present comparison and continuation direction").
standing: part of the supplied MODEL of two held components.
statement: plainNow h is the triple of the cost of the first component, the cost of the second, and the cost
 of the two recombined, read with no turn.
-/
import Definitions.Def_APFPaper5_K3_TwoComponents

set_option autoImplicit false
namespace APFPaper5.K3

/-- The two costs and the plain recombination, read with no turn. -/
def plainNow (h : Held2) : ℝ × ℝ × ℝ := (recA h, recB h, recSum h)

end APFPaper5.K3
