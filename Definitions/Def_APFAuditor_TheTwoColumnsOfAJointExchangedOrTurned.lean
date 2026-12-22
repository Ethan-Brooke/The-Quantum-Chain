/-
name: APFAuditor_TheTwoColumnsOfAJointExchangedOrTurned
title: The two columns of a joint exchanged, or turned
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (264 and 265), Closet branches auditor/264-56ee33d1 and auditor/265-6885e33d, 21 December 2026; research, carried
 under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. exchangeColumns, phaseColumns: the two acts on a number with two headings.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_AJointWhoseTwoDiagonalsHaveEqualProductsOfSizes
import Theorems.Thm_APFAuditor_for_a_joint_not_nought_the_third_axis_side_is_settled_by_the_first_two_and_a_single_product_cannot_have_a_definite_side_on_both_the_first_two_axes

set_option autoImplicit false

namespace Auditor265

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.TheTieAlongTheAxes

open Builder.ThreeSides600

def exchangeColumns (a : Num4) : Num4 := ⟨a.y, a.z, a.r, a.x⟩

def phaseColumns (a : Num4) : Num4 := ⟨a.x, -a.r, -a.z, a.y⟩

end Auditor265
