/-
name: APFBuilder_APlaceInOnePieceForTheMovesOfTwo
title: A place in one piece for the moves of two
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, one place is one piece (Closet builder/655), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: MoveOfTheOne, MoveOfTheOther, OnePiece, OnePieceByHolds, Of, three. A move takes ones own ways by one rule and leaves the other, and a part is shut to both when no move of either leaves it.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AChangeOfOnesOwnWaysTakenAtThePlace
import Theorems.Thm_APFSib_If_a_change_of_two_ways_of_either_is_a_rearrangement_of_the_rings_there_that_leaves_the_other_then_from_one_shared_ring_each_way_has_a_ring_with_each_and_as_many

set_option autoImplicit false

namespace APFBuilder.OnePiece655

open APFSib.EachWayDerived APFSib.EveryRing

variable {A B ι : Type}

/-- a move of the one: it carries each ring there to a ring there, takes the one's ways along by one rule, and leaves the other's -/
def MoveOfTheOne (a : ι → Option A) (b : ι → Option B) (f : ι → ι) : Prop :=
  ∃ s : A → A, ∀ r, a (f r) = (a r).map s ∧ b (f r) = b r

/-- a move of the other, the same the other way about -/
def MoveOfTheOther (a : ι → Option A) (b : ι → Option B) (f : ι → ι) : Prop :=
  ∃ t : B → B, ∀ r, b (f r) = (b r).map t ∧ a (f r) = a r

/-- **One piece.** No part of the place is shut to both: a part that has a ring, and that no move of either carries a ring out of, is all of it. -/
def OnePiece (a : ι → Option A) (b : ι → Option B) : Prop :=
  ∀ S : ι → Prop, (∃ r, S r) → (∀ f, MoveOfTheOne a b f → ∀ r, S r → S (f r)) → (∀ f, MoveOfTheOther a b f → ∀ r, S r → S (f r)) → ∀ r, S r

/-- the same with holds, which rearrange the rings (installed, P2): no part is shut to the holds of both -/
def OnePieceByHolds (a : ι → Option A) (b : ι → Option B) : Prop :=
  ∀ S : ι → Prop, (∃ r, S r) → (∀ (p : Equiv.Perm ι) (s : Equiv.Perm A), (∀ r, a (p r) = (a r).map s ∧ b (p r) = b r) → ∀ r, S r → S (p r)) →
    (∀ (p : Equiv.Perm ι) (t : Equiv.Perm B), (∀ r, b (p r) = (b r).map t ∧ a (p r) = a r) → ∀ r, S r → S (p r)) → ∀ r, S r

/-- the rings of one pair of ways -/
abbrev Of (a : ι → Option A) (b : ι → Option B) (r : ι) := {w // a w = a r ∧ b w = b r}

/-- the ways at three rings: the one at its first with the other at its first, the one at its second with the other at either -/
def three : Fin 3 → Bool × Bool := ![(false, false), (true, false), (true, true)]

end APFBuilder.OnePiece655
