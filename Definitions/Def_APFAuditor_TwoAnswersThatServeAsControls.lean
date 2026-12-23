/-
name: APFAuditor_TwoAnswersThatServeAsControls
title: Two answers that serve as controls
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 303, private checks notified for research intake by Auditor 304 (Closet auditor/303), 23 December 2026, 15:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: cross, wave, both. One of yes and no, and one of whole numbers.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheMirrorAsAFamilyOfMarksAndAFamilyTurnedRightOver
import Theorems.Thm_APFSib_If_the_two_at_one_place_are_one_occupant_whose_own_step_moves_both_sides_at_once_the_mirror_stands_still_and_what_is_held_between_them_has_one_turn

set_option autoImplicit false

namespace APFAuditor.Diagonal303

open APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.Proposition APFSib.TheCalculussRing

/-- Even all coincident starts can pass while a relative quarter fails. -/
def cross (x y : Stand) : Bool := x.2 == y.1

/-- A signed reader may change everywhere without going to its negative.
The common component carries twice the weight of the reflected one. -/
def wave (x : Stand) : ℤ := if x.1 then -1 else 1

def both (x y : Stand) : ℤ :=
  2 * wave (on x y) + wave (on x (APFSib.OnlyOne.reflected y))

end APFAuditor.Diagonal303
