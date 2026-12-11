/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFPaper5_K3_MarkOfHeld
title: The direction of a held state in the three-direction mark space, and the number between two held states
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper5_K3_ThreeDirections; Thm_APFPaper5_K1_rank_three (the score between a mark and its turn is
 (1 + x) / 2). Paper 5 Supplement v7.33:40-52 and 3037-3040 (K1).
standing: part of the supplied MODEL of two held components.
statement: markDirection h is the triple: twice the first cross term, twice the second cross term, and the
 cost of the first component minus the cost of the second. overlap h k is the square of the cross term of
 cost between h and k plus the square of the cross term between h and the quarter turn of k.
-/
import Definitions.Def_APFPaper5_K3_ThreeDirections
import Definitions.Def_APFPaper5_K3_HeldMaps
import Definitions.Def_APFPaper5_K3_LinearOnTwoComponents

set_option autoImplicit false
namespace APFPaper5.K3

/-- The direction of a held state in the three-direction mark space. -/
def markDirection (h : Held2) : V3 := ⟨2 * crossRe h, 2 * crossIm h, recA h - recB h⟩

/-- The number between two held states, before dividing by their costs. -/
def overlap (h k : Held2) : ℝ :=
  (h.a1 * k.a1 + h.a2 * k.a2 + h.b1 * k.b1 + h.b2 * k.b2) *
      (h.a1 * k.a1 + h.a2 * k.a2 + h.b1 * k.b1 + h.b2 * k.b2) +
    (h.a2 * k.a1 - h.a1 * k.a2 + h.b2 * k.b1 - h.b1 * k.b2) *
      (h.a2 * k.a1 - h.a1 * k.a2 + h.b2 * k.b1 - h.b1 * k.b2)

end APFPaper5.K3
