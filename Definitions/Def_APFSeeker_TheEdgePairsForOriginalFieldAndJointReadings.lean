/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_TheEdgePairsForOriginalFieldAndJointReadings
title: Edge pairs in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, EdgePairs141.lean and its original source and build records.
statement: Compare horizontal neighbors across the bottom and top, and vertical neighbors across the left and right, with the same geometric orientation.
-/
import Theorems.Thm_APFOccupant_with_one_turned_square_at_every_place_every_squares_corners_grouped_by_loop_are_kept_by_its_own_half_turn_just_where_the_world_is_a_tube_array

set_option autoImplicit false

namespace Seeker.EdgePairs141

open APFOne.TilingUnderH APFOccupant.LocalHalfTurn APFOccupant.OneRound

abbrev Point := ℤ × ℤ

def east (q : Point) : Point := (q.1+1,q.2)

def north (q : Point) : Point := (q.1,q.2+1)

def far (q : Point) : Point := (q.1+1,q.2+1)

/-- The two diagonal tests, considered separately on each square. -/
def Diagonals (S : Set Point) : Prop := ∀ q : Point,
    (SameLoop S q (far q) ↔ SameLoop S (halfAbout q q) (halfAbout q (far q))) ∧
    (SameLoop S (east q) (north q) ↔ SameLoop S (halfAbout q (east q)) (halfAbout q (north q)))

/-- Compare horizontal neighbors across the bottom and top, and vertical
    neighbors across the left and right, with the same geometric orientation. -/
def OppositeEdges (S : Set Point) : Prop := ∀ q : Point,
    (SameLoop S q (east q) ↔ SameLoop S (north q) (far q)) ∧
    (SameLoop S q (north q) ↔ SameLoop S (east q) (far q))

end Seeker.EdgePairs141
