/-
name: APFSib_TheMarksOnTheRingsBetweenTwoSides
title: The marks on the rings between two sides
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, P10 in one place (Closet sib/Research/P10_in_one_place_2026-12-23), 23 December 2026, 15:16. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: onTheRings. Each of mine with each of yours, standing where the ring between them stands.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ARingBetweenTwoSidesAndAStepOfASide
import Theorems.Thm_APFSib_A_step_of_a_side_is_one_step_of_the_ring_between_and_the_own_step_of_the_one_turns_it_right_over_and_held_along_that_step_both_sides_go_the_same_way_round

set_option autoImplicit false

namespace APFSib.InOnePlace

open APFSib.ThisIsAdditivity APFSib.PutTogether APFSib.TheCalculussRing APFSib.Nowhere APFSib.BothWays

variable {V₀ V₁ X : Type} [DecidableEq V₀] [DecidableEq V₁]

/-- The marks on the rings between: each of mine with each of yours, standing where the ring between their two ways stands. -/
def onTheRings (z : V₀ → V₁ → Between) (s : Family V₀) (t : Family V₁) : Family (V₀ × V₁) :=
  (s ×ˢ t).map fun p => ((p.1.1, p.2.1), z p.1.1 p.2.1 p.1.2 p.2.2)

end APFSib.InOnePlace
