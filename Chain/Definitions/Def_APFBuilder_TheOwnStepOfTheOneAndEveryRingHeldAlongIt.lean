/-
name: APFBuilder_TheOwnStepOfTheOneAndEveryRingHeldAlongIt
title: The own step of the one and every ring held along it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder, held along the own step of the one (Closet builder/652), 23 December 2026. Research, carried under record 196. Definitions are placed apart from theorems.
status: definitions only.
statement: in words.
 Defined here: oneStep, EveryRingIsHeld. Both sides turn, each in the way it goes round.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_TheRingsOfAPlaceAHoldOfAContextAndATurnAsTheKnockOfEveryRingOfIt
import Theorems.Thm_APFBuilder_If_what_stands_between_two_occupants_is_rings_that_tell_of_both_each_is_a_ring_that_both_own_and_it_takes_the_one_turn_of_either_the_same_way_round

set_option autoImplicit false

namespace APFBuilder.HeldAlongTheOnesStep652

open APFBuilder.TheCommonKnock651 APFSib.TheCalculussRing APFSib.PutTogether APFSib.Proposition APFSib.ThisIsAdditivity

variable {ι : Type}

/-- **the own step of the one:** both sides turn, each in the way it goes round -/
def oneStep (w w' : Bool) (mine yours : ι → Bool) (q : Rings ι) : Rings ι := turnAs w' yours (turnAs w mine q)

/-- **"Every ring at a place is held", along the own step of the one:** no ring of either side is left where it stands -/
def EveryRingIsHeld (w w' : Bool) (mine yours : ι → Bool) : Prop := ∀ (q : Rings ι) (r : ι), (mine r || yours r) = true → oneStep w w' mine yours q r ≠ q r

end APFBuilder.HeldAlongTheOnesStep652
