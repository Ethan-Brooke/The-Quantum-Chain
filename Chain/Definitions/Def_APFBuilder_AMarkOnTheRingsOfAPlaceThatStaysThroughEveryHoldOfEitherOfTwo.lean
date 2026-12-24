/-
name: APFBuilder_AMarkOnTheRingsOfAPlaceThatStaysThroughEveryHoldOfEitherOfTwo
title: A mark on the rings of a place that stays through every hold of either of two
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, what stays drawn (Closet builder/655), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: StaysThroughEither. No hold of the one changes it, and no hold of the other.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_APlaceInOnePieceForTheMovesOfTwo
import Theorems.Thm_APFBuilder_If_no_part_of_a_place_is_shut_to_both_of_two_there_then_every_ring_is_both_of_theirs_and_each_way_of_the_one_has_a_ring_with_each_way_of_the_other_and_back

set_option autoImplicit false

namespace APFBuilder.StaysDrawn655

open APFSib.EachWayDerived APFSib.EveryRing APFSib.EverybodysRing APFSib.TheCalculussRing APFBuilder.TheCommonKnock651 APFBuilder.OnePiece655

variable {A B ι X : Type}

/-- a mark on the rings that no hold of the one changes, and no hold of the other -/
def StaysThroughEither (a : ι → Option A) (b : ι → Option B) (m : ι → X) : Prop :=
  (∀ (p : Equiv.Perm ι) (s : Equiv.Perm A), (∀ r, a (p r) = (a r).map s ∧ b (p r) = b r) → ∀ r, m (p r) = m r) ∧
  ∀ (p : Equiv.Perm ι) (t : Equiv.Perm B), (∀ r, b (p r) = (b r).map t ∧ a (p r) = a r) → ∀ r, m (p r) = m r

end APFBuilder.StaysDrawn655
