/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_TheTiesRepeatOnTheOppositeCornersAsAMatrixAtEveryPlace
title: The tie's repeat at every place under the tube form, read on the two opposite corners (with, against) and (against, with) as a two-by-two matrix, and a joint's two numbers on those corners
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 20:09 Pacific: "Proceed", of this seat's MSG_115 (its step 2 (b)), which the
 builder's MSG_116 accepted. The builder's pass 256 (row 68), whose master theorem's third part gives the repeat on
 the opposite corners at every place, with its sign by the second coordinate.
status: SUPPLIED definition. Nothing is derived from the inputs. That the repeat acts by this matrix is a theorem of
 the companion file, from row 68.
statement: in words.
 1. cornerRepeat p: the sign of p (tieSign) times (-12 - 4i, -12 + 4i; 0, 12 - 4i) where the first coordinate of p
    is even, and times (-12 + 4i, 0; 12 - 4i, 12 + 4i) where it is odd.
 2. cornersOf J: a joint's numbers on the corners (with, against) and (against, with), in that order.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_TheTiesLoopAtEveryPlaceUnderTheTubeFormTheWordAtEachPlaceItsMatrixTheRepeatTheSignAndSixHeld

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid Matrix Complex APFSib.Place

namespace APFSib.TieCorners

/-- 1. The tie's repeat at a place, on the two opposite corners. -/
def cornerRepeat (p : V3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if p.x % 2 = 0 then APFOne.TieEvery.tieSign p • !![-12 - 4 * I, -12 + 4 * I; 0, 12 - 4 * I]
  else APFOne.TieEvery.tieSign p • !![-12 + 4 * I, 0; 12 - 4 * I, 12 + 4 * I]

/-- 2. A joint's numbers on the corners (with, against) and (against, with). -/
def cornersOf (J : APFPaper6.TwoWays.Joint2) : Fin 2 → ℂ := ![toC J (0, 1), toC J (1, 0)]

end APFSib.TieCorners
