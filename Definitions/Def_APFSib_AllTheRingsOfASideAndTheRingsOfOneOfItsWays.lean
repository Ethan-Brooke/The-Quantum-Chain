/-
name: APFSib_AllTheRingsOfASideAndTheRingsOfOneOfItsWays
title: All the rings of a side and the rings of one of its ways
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, at one place, every ring, two members and each way with each way (Closet sib/Research, four folders of 2026-12-23), 23 December 2026, 16:09 to 16:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: allOf, oneWay. A ring may be of no way of a side.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTwoHoldTogetherDrawnOnRingsThatAreBothOfTheirs
import Theorems.Thm_APFSib_If_each_way_of_the_one_has_a_ring_with_each_way_of_the_other_then_two_families_of_pairs_stand_alike_on_the_rings_exactly_when_they_have_the_same_number_for_every_pair

set_option autoImplicit false

namespace APFSib.EverybodysRing

open APFSib.Proposition APFSib.PutTogether APFBuilder.TheCommonKnock651

variable {A ι : Type}

/-- the rings of a side: those that are of some way of it -/
def allOf (a : ι → Option A) : ι → Bool := fun r => (a r).isSome

/-- the rings of one way of a side -/
def oneWay [DecidableEq A] (a : ι → Option A) (k : A) : ι → Bool := fun r => decide (a r = some k)

end APFSib.EverybodysRing
