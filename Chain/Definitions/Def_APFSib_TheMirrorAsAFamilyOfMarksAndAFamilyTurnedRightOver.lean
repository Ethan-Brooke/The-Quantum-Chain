/-
name: APFSib_TheMirrorAsAFamilyOfMarksAndAFamilyTurnedRightOver
title: The mirror as a family of marks and a family turned right over
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, there is only one (Closet sib/Research/There_is_only_one_2026-12-23), 23 December 2026, 15:03 to 15:07. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: reflected, facing, over. Each mark with the reflection of each of the other side.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTwoHoldTogetherAsAFamilyOfPairsAndReadingOnlyThroughMultiplicity
import Theorems.Thm_APFSib_If_the_adding_sentence_reaches_what_two_hold_together_whatever_is_read_of_it_goes_by_the_pairs_of_their_two_numbers_and_nothing_more_and_a_turn_of_either_is_one_turn

set_option autoImplicit false

namespace APFSib.OnlyOne

open APFSib.Proposition APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFSib.Nowhere

/-- the two outputs read the other way round -/
def reflected (q : Stand) : Stand := (q.2, q.1)

variable {V₀ V₁ : Type}

/-- **The mirror:** each mark of the one's with the reflection of each of the other's. -/
def facing (s : Family V₀) (t : Family V₁) : Family (V₀ × V₁) := together s (t.map fun m => (m.1, reflected m.2))

/-- every mark turned right over -/
def over {W : Type} (s : Family W) : Family W := s.map fun m => (m.1, reverse m.2)

end APFSib.OnlyOne
