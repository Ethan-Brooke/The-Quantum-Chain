/-
name: APFSib_AChangeOfOnesOwnWaysTakenAtThePlace
title: A change of ones own ways taken at the place
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, at one place, every ring, two members and each way with each way (Closet sib/Research, four folders of 2026-12-23), 23 December 2026, 16:09 to 16:32. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: TakenByTheOne, TakenByTheOther, HoldsOfEither. For the one, for the other, and for any two ways of either.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_Two_at_one_place_in_that_sense_are_two_members_of_one_context_and_where_no_two_rings_are_of_the_same_two_ways_the_rings_are_the_pairs_of_ways

set_option autoImplicit false

namespace APFSib.EachWayDerived

open APFSib.EveryRing

variable {A B ι : Type}

/-- my hold `s` of my ways, taken at the place: it rearranges the rings there, my way goes by `s`, and the other's stays where it is -/
def TakenByTheOne (a : ι → Option A) (b : ι → Option B) (s : Equiv.Perm A) : Prop :=
  ∃ p : Equiv.Perm ι, ∀ r, a (p r) = (a r).map s ∧ b (p r) = b r

/-- the other's hold, the same the other way about -/
def TakenByTheOther (a : ι → Option A) (b : ι → Option B) (t : Equiv.Perm B) : Prop :=
  ∃ p : Equiv.Perm ι, ∀ r, b (p r) = (b r).map t ∧ a (p r) = a r

/-- Either can change over any two of its own ways, and that is a hold of what they hold. -/
structure HoldsOfEither [DecidableEq A] [DecidableEq B] (a : ι → Option A) (b : ι → Option B) : Prop where
  mine : ∀ k k', TakenByTheOne a b (Equiv.swap k k')
  yours : ∀ l l', TakenByTheOther a b (Equiv.swap l l')

end APFSib.EachWayDerived
