/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_TheRoundAboutOneTurnedSquareTwiceRoundTheShearedTilingAndOnePeriodOfSideFourWithTheTubeSquaresAndTheShearedSquares
title: The round about one turned square; twice round; the sheared tiling of the plane; and one period of the
 plane, side four, with the tube array's squares and the sheared tiling's squares
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 09:04 Pacific: "tube array", to this seat's question
 of that morning: next, the tube array itself from least price without every place alike, or the Seeker's 139 in
 master form. Drawn on: pass 608 (K from A2's least price at epsilon each, any finite world); row 495 (the plane:
 corner, rotSq, K, tubeArray; K and the quarter turn about every loop square give the tube array); row 496 (in
 space: K and closure give straight tubes; a quarter turn about one line along the third axis keeps every tube
 one way); pass 605 (the strip's round, (a, b) to (-b, a), which is the grid's quarter turn about the origin);
 the review of the strip's superposition form as the occupant's one input, its S4.
status: SUPPLIED. Typing choices of this seat, named below. Nothing here is an input.
statement: definitions, on the plane of row 495, squares named by their lower-left corner.
 1. KeptByTheRound S s0: the round about the square s0 (a quarter turn about its centre, row 495's rotSq) takes
    every square of S to a square of S.
 2. KeptByTwiceRound S s0: twice round about s0, the half turn, does.
 3. shearedTiling: rows of squares two high, each row moved one step along the first axis from the row below.
    Every place is a corner of exactly one of its squares, and it is no tube array.
 4. Place4, corners4: one period of the plane, side four in each axis, with a square's four corners.
 5. tube4: the tube array's squares in that period. sheared4: the sheared tiling's squares in it.
note: The round about one turned square is a symmetry asked of the whole world at one loop. It is S's round read
 in space at an occupant's own loop: a reading, not an input, and not ruled.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheTurnedSquaresAtAPlaceA2sPriceAtEpsilonEachEveryPlaceSeeingATurnedSquareOneAtEveryPlaceAndOnePeriodOfTheGridWithTheTubeSquares
import Definitions.Def_APFOne_TheTilingUnderHASquareOfTheGridByItsLowerLeftCornerACornerTheGridsTurnsAndMovesOnPlacesAndSquaresKAndHAndTheTubeArray

set_option autoImplicit false

namespace APFOccupant.OneRound

open APFOne.TilingUnderH

/-- 1. The round about the square `s0` keeps `S`: every square of `S`, turned a quarter turn about the centre of
`s0`, is a square of `S`. -/
def KeptByTheRound (S : Set (ℤ × ℤ)) (s0 : ℤ × ℤ) : Prop := ∀ s ∈ S, rotSq s0 s ∈ S

/-- 2. Twice round about `s0` keeps `S`: the half turn about the centre of `s0`. -/
def KeptByTwiceRound (S : Set (ℤ × ℤ)) (s0 : ℤ × ℤ) : Prop := ∀ s ∈ S, rotSq s0 (rotSq s0 s) ∈ S

/-- 3. The sheared tiling: rows two high, each row of squares one step along from the row below. -/
def shearedTiling : Set (ℤ × ℤ) := {s | s.2 % 2 = 0 ∧ (s.1 - s.2 / 2) % 2 = 0}

/-- 4. One period of the plane, side four, and the four corners of a square named by its lower-left corner. -/
abbrev Place4 : Type := ZMod 4 × ZMod 4

def corners4 (s : Place4) : Finset Place4 := {s, (s.1 + 1, s.2), (s.1, s.2 + 1), (s.1 + 1, s.2 + 1)}

/-- 5. The tube array's squares in one period, and the sheared tiling's. -/
def tube4 : Finset Place4 := {(0, 0), (2, 0), (0, 2), (2, 2)}

def sheared4 : Finset Place4 := {(0, 0), (2, 0), (1, 2), (3, 2)}

end APFOccupant.OneRound
