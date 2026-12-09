/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFPaper6_TheRulesCycleOnAPatternAlongTheFirstAxisWithPartsInAnyRing
title: A pattern along the first axis, the two headings' parts of a number and a number scaled, with parts in any commutative ring; a number with real parts read as a held state of the K layer; a held state scaled
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 20:14 Pacific time: "Let’s get these all fixed then move on". A
 direction. No ruling. Each definition is pass 143's (Def_APFPaper6_TurnsMadeByRunningTheRule) or pass
 133's reading (Def_APFPaper6_ATurnInPlace, heldOfNum), with the parts of a number taken in a ring as in
 pass 159 (Def_APFPaper6_AWaysNumberWithPartsInAnyRing).
status: SUPPLIED definitions, copying those passes. Nothing chosen anew. No declared input is consumed.
statement: alongFirstK; forwardPartK; backwardPartK; nscaleK; heldOfK; scaleHeld.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFPaper6_AWaysNumberWithPartsInAnyRing
import Definitions.Def_APFPaper6_TurnsMadeByRunningTheRule

set_option autoImplicit false

namespace APFPaper6.TurnRuleK

open APFPaper6.TurnRule3

variable {K : Type*} [CommRing K]

/-- A number at every place that is the same along the second and third axes. -/
def alongFirstK (F : ℤ → NumK K) (x : V3) : NumK K := F x.x

/-- Twice the part of a number on the heading forward along the first axis. -/
def forwardPartK (q : NumK K) : NumK K := plusK q (sideK 0 q)

/-- Twice the part of a number on the heading back along the first axis. -/
def backwardPartK (q : NumK K) : NumK K := minusK q (sideK 0 q)

/-- A number scaled, part by part. -/
def nscaleK (c : K) (q : NumK K) : NumK K := ⟨c * q.r, c * q.x, c * q.y, c * q.z⟩

/-- A number with real parts read as a held state of the K layer, as pass 133 reads a number along the
first axis. -/
def heldOfK (q : NumK ℝ) : APFPaper5.K3.Held2 := ⟨q.r, q.x, q.y, -q.z⟩

/-- A held state scaled, component by component. -/
def scaleHeld (k : ℝ) (h : APFPaper5.K3.Held2) : APFPaper5.K3.Held2 :=
  ⟨k * h.a1, k * h.a2, k * h.b1, k * h.b2⟩

end APFPaper6.TurnRuleK
