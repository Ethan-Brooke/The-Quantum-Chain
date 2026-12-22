/-
name: APFAuditor_AJointWhoseTwoDiagonalsHaveEqualProductsOfSizes
title: A joint whose two diagonals have equal products of sizes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (264 and 265), Closet branches auditor/264-56ee33d1 and auditor/265-6885e33d, 21 December 2026; research, carried
 under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. balanced: the test that every single product of two numbers meets.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheCommonCornerForTheOppositePairingAndAJointWhollyOnOneSide
import Theorems.Thm_APFBuilder_along_three_axes_the_number_of_sides_opposed_is_odd_on_the_product_and_even_on_the_opposite_pairing

set_option autoImplicit false

namespace Auditor265

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.TheTieAlongTheAxes

open Builder.ThreeSides600

def balanced (J : Joint2) : Prop :=
  (J.1.r^2 + J.1.x^2) * (J.2.y^2 + J.2.z^2) =
  (J.1.y^2 + J.1.z^2) * (J.2.r^2 + J.2.x^2)

end Auditor265
