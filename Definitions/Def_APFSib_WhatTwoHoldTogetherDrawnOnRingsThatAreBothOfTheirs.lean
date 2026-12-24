/-
name: APFSib_WhatTwoHoldTogetherDrawnOnRingsThatAreBothOfTheirs
title: What two hold together drawn on rings that are both of theirs
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, at one place, every ring, two members and each way with each way (Closet sib/Research, four folders of 2026-12-23), 23 December 2026, 16:09 to 16:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: drawn. Each ring of one way of either, with a start of its own.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheRingsOfAGridOfTheWaysOfTwoSides
import Theorems.Thm_APFSib_With_one_ring_for_each_way_of_the_one_with_each_of_the_other_a_turn_of_all_of_either_is_the_same_on_the_rings_of_both_and_all_they_leave_untold_is_one_on_and_the_other_back

set_option autoImplicit false

namespace APFSib.AtOnePlace

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFSib.Nowhere

variable {A B ι X : Type} [DecidableEq A] [DecidableEq B] [DecidableEq ι] [Fintype ι]

/-- What the two hold together (record 264), drawn on the rings that are both of theirs. Ring `r` is of way `a r` of the one and `b r` of the other,
and starts at `q r`. On it come the pairs of those two ways, and no others. -/
def drawn (a : ι → A) (b : ι → B) (q : ι → Stand) (P : Family (A × B)) : Family ι :=
  ∑ r, (P.filter fun m => m.1 = (a r, b r)).map fun m => (r, on m.2 (q r))

variable (a : ι → A) (b : ι → B) (q : ι → Stand)

end APFSib.AtOnePlace
