/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_PlaceAsCarrier
title: The two-part number of a place of the grid world read as two held components of the K layer; a direction of the grid read in the K layer's mark space; and a pattern multiplied by one number on the far side
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_ThereAndBack and what it rests on (the grid world, passes 61 to 75);
 Def_APFPaper5_K3_TwoComponents, MarkOfHeld, CarrierFrame (the K layer, 2026-11-12 to 14). The author's
 word of 2026-11-19 19:09 HST ("Pro", read as "Proceed"), to this seat's "Next I would make the first
 pull-in: check a place of the grid world against the K layer's two-component checklist."
status: SUPPLIED. These are a reading of one set of objects as another. The choice of reading is this
 seat's: the part of the number on one heading of the first axis is taken as component A, the part on
 the other heading as component B.
statement: heldOf a b c d is the K layer's held state with values and rates a, b for A and c, d for B.
 coordsOf a b c d is the same four numbers as real coordinates. dirOf reads a direction of the grid in
 the K layer's mark space: the grid's first axis as the mark space's third, the grid's third as the mark
 space's first, reversed. h6rmul x u multiplies each of the six numbers of a pattern by u on the far
 side.
-/
import Definitions.Def_APFPaper6_ThereAndBack
import Definitions.Def_APFPaper5_K3_MarkOfHeld
import Definitions.Def_APFPaper5_K3_CarrierFrame

set_option autoImplicit false
namespace APFPaper6.TurnRule3

/-- The two-part number of a place, read as two held components of the K layer. -/
def heldOf (a b c d : ℤ) : APFPaper5.K3.Held2 := ⟨(a : ℝ), (b : ℝ), (c : ℝ), (d : ℝ)⟩

/-- The same four numbers as real coordinates. -/
def coordsOf (a b c d : ℤ) : ℝ × ℝ × ℝ × ℝ := ((a : ℝ), (b : ℝ), (c : ℝ), (d : ℝ))

/-- A direction of the grid read in the K layer's mark space. -/
def dirOf (v : V3) : APFPaper5.K3.V3 := ⟨-(v.z : ℝ), (v.y : ℝ), (v.x : ℝ)⟩

/-- Every number of a pattern multiplied by one number on the far side. -/
def h6rmul (x : Headings6) (u : Num4) : Headings6 :=
  ⟨qmul x.px u, qmul x.mx u, qmul x.py u, qmul x.my u, qmul x.pz u, qmul x.mz u⟩

end APFPaper6.TurnRule3
