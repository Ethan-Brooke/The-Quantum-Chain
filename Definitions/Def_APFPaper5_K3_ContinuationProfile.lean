/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K3_ContinuationProfile
title: The continuation profile of two held components: the plain records read after any turn of one component
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: FOUNDATION_INPUTS B01 (a physical object is its admissible continuation profile). The adopted continuity
 hypothesis (a turn that changes the number in a relation is admissible). Paper 5 Supplement v7.33:1824-1832
 ("relative orientation remains represented whenever it changes a later recombination record").
standing: part of the supplied MODEL. It takes as continuations the turns of one component by a unit pair, and
 as records the two component costs and the plain recombination. The quarter-turned recombination is NOT put
 in as a record.
statement: plainAfterTurn h (c, s, t) says that (c, s) is a unit pair and t is the triple of plain records of
 h after component B is turned by (c, s).
-/
import Definitions.Def_APFPaper5_K3_TwoComponents

set_option autoImplicit false
namespace APFPaper5.K3

/-- The plain records read after a turn of component B by a unit pair. -/
def plainAfterTurn (h : Held2) (x : ℝ × ℝ × (ℝ × ℝ × ℝ)) : Prop :=
  x.1 * x.1 + x.2.1 * x.2.1 = 1 ∧
    x.2.2 = (recA (relativeTurn x.1 x.2.1 h), recB (relativeTurn x.1 x.2.1 h),
      recSum (relativeTurn x.1 x.2.1 h))

end APFPaper5.K3
