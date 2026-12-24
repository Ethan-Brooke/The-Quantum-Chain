/-
name: APFSib_TheRingsOfAGridOfTheWaysOfTwoSides
title: The rings of a grid of the ways of two sides
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, both turn it (Closet sib/Research/Both_turn_it_2026-12-23), 23 December 2026, 15:58 and 16:01. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: mine, yours, filled, both. With a ring for a way of the one and none of the other.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatIsAskedOfAValueOfTwoSides
import Theorems.Thm_APFSib_A_value_of_two_sides_that_goes_to_a_next_stand_with_either_and_changes_at_every_common_knock_is_the_two_stands_taken_together_up_to_its_start_and_which_way_round

set_option autoImplicit false

namespace APFSib.TheGrid

open APFSib.Proposition APFSib.PutTogether APFSib.TheCalculussRing APFSib.OnlyOne APFBuilder.TheCommonKnock651

variable {A B : Type} [DecidableEq A] [DecidableEq B]

/-- the rings of a way of mine, and of a way of yours -/
def mine (k : A) : Option A × Option B → Bool := fun r => decide (r.1 = some k)

def yours (l : B) : Option A × Option B → Bool := fun r => decide (r.2 = some l)

/-- each ring stands at the turns of its one way and of its other, taken together; none has no turns -/
def filled (x : A → Stand) (y : B → Stand) : Rings (Option A × Option B) := fun r => on (r.1.elim rest x) (r.2.elim rest y)

/-- what the two hold together (record 264): the rings that are both of theirs -/
def both (x : A → Stand) (y : B → Stand) : Rings (A × B) := fun r => filled x y (some r.1, some r.2)

end APFSib.TheGrid
