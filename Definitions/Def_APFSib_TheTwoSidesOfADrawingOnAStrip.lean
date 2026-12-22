/-
name: APFSib_TheTwoSidesOfADrawingOnAStrip
title: The two sides of a drawing on a strip
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, 21 December 2026, 20:22 Pacific; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. sides: the marks of a drawing counted at each of its two sides.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheStripsSuperpositionFormReEntryOfTheTwoSidesTheCrossingOfOneTheRoundTheRoundTheOtherWayAndBothWaysHeldTogether
import Definitions.Def_APFSib_BInTheMarkBBesideTheMarkAndTheFourWaysOfStandingAtTheFirstsMarks
import Theorems.Thm_APFSib_beside_the_mark_and_in_the_mark_are_one_form_where_the_whole_space_re_enters_the_mark_and_at_each_of_four_ways_of_standing_a_turn_of_either_is_a_turn_of_it

set_option autoImplicit false

namespace APFSib.OnTheFirstsStrip

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

open APFSib.OwnStep APFSib.SecondStays APFSib.StandsIn

/-- The two sides of a drawing on a strip: its marks counted at each side. -/
def sides (y : FamilyN 1) : G × G := ((y.map fun d => sign ((d 0).2 3)).sum, (y.map fun d => sign ((d 0).2 7)).sum)

end APFSib.OnTheFirstsStrip
