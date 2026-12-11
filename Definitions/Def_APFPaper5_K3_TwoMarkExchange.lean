/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFPaper5_K3_TwoMarkExchange
title: Two more arrays in the two-mark model: the mirror that exchanges the marks, and a slanted mark
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: as Def_APFPaper5_K3_TwoMarkModel.
standing: part of the supplied MODEL. Not ledger data; no declared input produces it.
statement: mirror u v is the reflection across the line midway between the fixed mark and the mark along
 (u, v). slantMark t is a repeatable array that is never its own transpose
 (Thm_APFPaper5_K3_two_mark_range, slantMark_not_selfReverse).
-/
import Definitions.Def_APFPaper5_K3_TwoMarkModel

set_option autoImplicit false
namespace APFPaper5.K3

/-- The reflection that exchanges the fixed mark and the mark along `(u, v)`. -/
def mirror (u v : ℝ) : M2 := ⟨u, v, v, -u⟩

/-- A slanted repeatable mark. -/
def slantMark (t : ℝ) : M2 := ⟨t, 1, t * (1 - t), 1 - t⟩

end APFPaper5.K3
