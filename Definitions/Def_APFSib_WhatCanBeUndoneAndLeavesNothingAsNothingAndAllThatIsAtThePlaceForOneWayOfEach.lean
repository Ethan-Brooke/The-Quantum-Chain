/-
name: APFSib_WhatCanBeUndoneAndLeavesNothingAsNothingAndAllThatIsAtThePlaceForOneWayOfEach
title: What can be undone and leaves nothing as nothing, and all that is at the place for one way of each
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, what can be undone (Closet sib/Research/What_can_be_undone_2026-12-23), 23 December 2026, 17:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Undoable, there. Where every ring is both of theirs.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AChangeOfOnesOwnWaysTakenAtThePlace
import Theorems.Thm_APFSib_If_a_change_of_two_ways_of_either_is_a_rearrangement_of_the_rings_there_that_leaves_the_other_then_from_one_shared_ring_each_way_has_a_ring_with_each_and_as_many

set_option autoImplicit false

namespace APFSib.WhatCanBeUndone

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFSib.Nowhere APFSib.AtOnePlace

variable {A B ι S : Type}

/-- A change that can be undone, that leaves nothing as nothing, and that takes what is there in the first case to what is there in the second. -/
def Undoable (nothing s s' : S) : Prop := ∃ h back : S → S, (∀ u, back (h u) = u) ∧ h nothing = nothing ∧ h s = s'

variable [DecidableEq A] [DecidableEq B] [DecidableEq ι] [Fintype ι]

/-- what is at the place with the one in way `k` and the other in way `l`, each at some stand, where every ring is both of theirs -/
def there (a : ι → A) (b : ι → B) (q : ι → Stand) (x y : A → B → Stand) (k : A) (l : B) : Family ι :=
  drawn a b q (together ({(k, x k l)} : Family A) ({(l, y k l)} : Family B))

end APFSib.WhatCanBeUndone
